#!/usr/bin/env python3
"""Generate exact rational endpoint-check replay declarations for every direct-I row.

The generated Lean `native_decide` proofs evaluate only exact `Rat` arithmetic.  A
separate bridge theorem casts those checks to real endpoint inequalities, and the
proof-bearing leaf constructor connects them to `SeriesScalarPositivityLeaf`.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MARGIN = ROOT / "lean4/CurvatureFormalization/DirectIScalarMarginAudit.lean"
OUT = ROOT / "lean4/CurvatureFormalization/DirectIScalarEndpointReplay.lean"
CHUNK_SIZE = 512
BLOCK_SIZE = 64

text = MARGIN.read_text(encoding="utf-8")
chunks = {"mid100": [], "a005": []}
for region in chunks:
    pattern = rf"def {region}RowsChunk(\d{{3}}) : List DirectIScalarCornerRecord := \["
    for m in re.finditer(pattern, text):
        chunks[region].append(m.group(1))
assert len(chunks["mid100"]) == 64, len(chunks["mid100"])
assert len(chunks["a005"]) == 17, len(chunks["a005"])

header = r'''import CurvatureFormalization.DirectIScalarEndpointAudit

/-!
# Replay all exact rational endpoint certificates in Lean

Every archived row is checked against the exact rational finite-head plus signed
Euler--Maclaurin tail expressions at N₂=N₃=20.  These row checks prove all four
corner-enclosure obligations required by `SeriesScalarPositivityLeaf`, not just
the separate positive-margin arithmetic.  The analytic soundness of the endpoint
formulas comes from `SeriesModel` and `SharpTailEnclosures`.
-/

namespace CurvatureFormalization

/-- Split a list into 64-row blocks; if all blocks and the residual tail satisfy
`p`, then the entire list satisfies `p`. -/
theorem all_true_of_blocks64 {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (n : ℕ),
      (∀ i, i < n → ((xs.drop (64 * i)).take 64).all p = true) →
      (xs.drop (64 * n)).all p = true → xs.all p = true := by
  intro xs n
  induction n generalizing xs with
  | zero =>
      intro hBlocks hTail
      simpa using hTail
  | succ n ih =>
      intro hBlocks hTail
      have hsplit : xs = xs.take 64 ++ xs.drop 64 :=
        (List.take_append_drop 64 xs).symm
      rw [hsplit, List.all_append]
      have hfirst : (xs.take 64).all p = true := by
        simpa using hBlocks 0 (by omega)
      have hBlocks' : ∀ i, i < n →
          (((xs.drop 64).drop (64 * i)).take 64).all p = true := by
        intro i hi
        have h := hBlocks (i + 1) (by omega)
        simpa [List.drop_drop, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using h
      have hTail' : ((xs.drop 64).drop (64 * n)).all p = true := by
        have h := hTail
        simpa [List.drop_drop, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using h
      have hrest := ih (xs.drop 64) hBlocks' hTail'
      simp [hfirst, hrest]

'''
lines = [header]
all_region_chunk_theorems = {}
for region, chunksuffixes in chunks.items():
    total = 32576 if region == "mid100" else 8653
    pfx = region
    list_name = f"{region}.{region}Rows"
    all_chunk_thms = []
    for chunk_index, suffix in enumerate(chunksuffixes):
        chunk_name = f"{region}.{region}RowsChunk{suffix}"
        # Determine actual chunk length from global row count and 512 grouping.
        clen = min(CHUNK_SIZE, total - chunk_index * CHUNK_SIZE)
        nblocks = clen // BLOCK_SIZE
        tail_len = clen - nblocks * BLOCK_SIZE
        slice_names = []
        for b in range(nblocks):
            sname = f"{region}_chunk{suffix}_endpoint_slice{b:02d}_valid"
            slice_names.append(sname)
            lines.append(f"theorem {sname} :\n    (({chunk_name}.drop ({BLOCK_SIZE} * {b})).take {BLOCK_SIZE}).all directIScalarEndpointInputOK = true := by native_decide\n")
        tail_name = f"{region}_chunk{suffix}_endpoint_tail_valid"
        lines.append(f"theorem {tail_name} :\n    ({chunk_name}.drop ({BLOCK_SIZE} * {nblocks})).all directIScalarEndpointInputOK = true := by native_decide\n")
        chunk_thm = f"{region}_chunk{suffix}_endpoint_inputs_valid"
        all_chunk_thms.append(chunk_thm)
        lines.append(f"theorem {chunk_thm} : {chunk_name}.all directIScalarEndpointInputOK = true := by\n")
        lines.append(f"  apply all_true_of_blocks64 directIScalarEndpointInputOK {chunk_name} {nblocks}\n")
        lines.append("  · intro i hi\n    interval_cases i\n")
        for b, sname in enumerate(slice_names):
            lines.append(f"    · exact {sname}\n")
        lines.append(f"  · exact {tail_name}\n\n")
    # Aggregate all chunk checks into each full region list.
    allthm = f"{region}Rows_all_endpoint_inputs_valid"
    lines.append(f"theorem {allthm} : {list_name}.all directIScalarEndpointInputOK = true := by\n")
    lines.append("  simp only [" + list_name)
    lines.append(", List.all_append, " + ", ".join(all_chunk_thms) + "]\n\n")
    props = f"{region}Rows_endpoint_inputs_satisfy_bounds"
    lines.append(f"theorem {props} : ∀ r ∈ {list_name},\n    DirectIScalarBoxGeometry r ∧ DirectIScalarEndpointBounds r := by\n")
    lines.append(f"  exact (directIScalarEndpointInputCheck_spec_rows {list_name}).mp {allthm}\n\n")

lines.append(r'''/-- A point in the region of an archived recursive bisection tree belongs to
some leaf box in the depth-first leaf list. -/
theorem archive_cover_point_has_leaf
    {xLo xHi yLo yHi : ℚ}
    (tree : ArchiveCertificateData.RationalBoxBisection xLo xHi yLo yHi)
    {x y : ℝ}
    (hcover : ArchiveCertificateData.RationalBoxBisection.CoversPoint tree x y) :
    ∃ leaf : RationalBox, leaf ∈ archiveBoxLeaves tree ∧ InRationalBox leaf x y := by
  induction tree generalizing x y with
  | leaf xl xh yl yh =>
      rcases hcover with ⟨hxl, hxh, hyl, hyh⟩
      refine ⟨{ xLo := xl, xHi := xh, yLo := yl, yHi := yh }, ?_, ?_⟩
      · simp [archiveBoxLeaves]
      · exact ⟨hxl, hxh, hyl, hyh⟩
  | @splitX xLo xHi yLo yHi left right ihLeft ihRight =>
      rcases hcover with hleft | hright
      · obtain ⟨leaf, hmem, hpoint⟩ := ihLeft hleft
        exact ⟨leaf, List.mem_append.mpr (Or.inl hmem), hpoint⟩
      · obtain ⟨leaf, hmem, hpoint⟩ := ihRight hright
        exact ⟨leaf, List.mem_append.mpr (Or.inr hmem), hpoint⟩
  | @splitY xLo xHi yLo yHi lower upper ihLower ihUpper =>
      rcases hcover with hlower | hupper
      · obtain ⟨leaf, hmem, hpoint⟩ := ihLower hlower
        exact ⟨leaf, List.mem_append.mpr (Or.inl hmem), hpoint⟩
      · obtain ⟨leaf, hmem, hpoint⟩ := ihUpper hupper
        exact ⟨leaf, List.mem_append.mpr (Or.inr hmem), hpoint⟩

/-- The compact direct-I certificate proves positivity of the series-model scalar
on the complete root rectangle `[1/10,100] × [1/10,100]`. -/
theorem directIScalar_positive_on_mid100
    {a b : ℝ}
    (haLo : ((1 / 10 : ℚ) : ℝ) ≤ a) (haHi : a ≤ (100 : ℝ))
    (hbLo : ((1 / 10 : ℚ) : ℝ) ≤ b) (hbHi : b ≤ (100 : ℝ)) :
    0 < auxiliaryIOnSeriesModel a b := by
  have hcover := ArchiveCertificateData.RationalBoxBisection.complete
    ArchiveCertificateData.auxiliaryIMid100Cover a b haLo haHi hbLo hbHi
  obtain ⟨leaf, hleaf, hpoint⟩ := archive_cover_point_has_leaf
    ArchiveCertificateData.auxiliaryIMid100Cover hcover
  have hmemRowsBox : leaf ∈ mid100.mid100RowsBoxes := by
    rw [mid100.mid100RowsBoxes_match_archive]
    exact hleaf
  obtain ⟨r, hr, hboxEq⟩ := List.mem_map.mp hmemRowsBox
  subst leaf
  have hm : DirectIScalarCornerRecord.ValidMargin r :=
    mid100.mid100Rows_records_have_positive_margins r hr
  obtain ⟨hg, he⟩ := mid100Rows_endpoint_inputs_satisfy_bounds r hr
  exact directIScalarLeaf_positive r hm hg he a b hpoint

/-- The mixed strip certificate proves positivity on
`[1/20,1/10] × [1/10,100]`. -/
theorem directIScalar_positive_on_a005
    {a b : ℝ}
    (haLo : ((1 / 20 : ℚ) : ℝ) ≤ a) (haHi : a ≤ ((1 / 10 : ℚ) : ℝ))
    (hbLo : ((1 / 10 : ℚ) : ℝ) ≤ b) (hbHi : b ≤ (100 : ℝ)) :
    0 < auxiliaryIOnSeriesModel a b := by
  have hcover := ArchiveCertificateData.RationalBoxBisection.complete
    ArchiveCertificateData.auxiliaryIA005Cover a b haLo haHi hbLo hbHi
  obtain ⟨leaf, hleaf, hpoint⟩ := archive_cover_point_has_leaf
    ArchiveCertificateData.auxiliaryIA005Cover hcover
  have hmemRowsBox : leaf ∈ a005.a005RowsBoxes := by
    rw [a005.a005RowsBoxes_match_archive]
    exact hleaf
  obtain ⟨r, hr, hboxEq⟩ := List.mem_map.mp hmemRowsBox
  subst leaf
  have hm : DirectIScalarCornerRecord.ValidMargin r :=
    a005.a005Rows_records_have_positive_margins r hr
  obtain ⟨hg, he⟩ := a005Rows_endpoint_inputs_satisfy_bounds r hr
  exact directIScalarLeaf_positive r hm hg he a b hpoint

end CurvatureFormalization
''')
OUT.write_text(''.join(lines), encoding='utf-8')
print(f'generated {OUT} ({OUT.stat().st_size:,} bytes)')
print(f'generated endpoint native_decide chunks: {sum(len(x) for x in chunks.values())}; 64-row subproofs: {sum(sum((min(CHUNK_SIZE, (32576 if region=="mid100" else 8653)-i*CHUNK_SIZE))//BLOCK_SIZE for i,_ in enumerate(xs)) for region,xs in chunks.items())}')
