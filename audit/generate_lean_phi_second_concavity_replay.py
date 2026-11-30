#!/usr/bin/env python3
"""Generate chunked Lean `native_decide` replay for all compact phi'' leaves."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DATA_LEAN = ROOT / "lean4/CurvatureFormalization/PhiSecondConcavityData.lean"
REPLAY = ROOT / "lean4/CurvatureFormalization/PhiSecondConcavityReplay.lean"
CHUNK_SIZE = 512
BLOCK_SIZE = 64

text = DATA_LEAN.read_text(encoding="utf-8")
chunks = re.findall(r"def phiSecondCornerRowsChunk(\d{3}) : List PhiSecondCornerRecord := \[", text)
assert len(chunks) == 34, len(chunks)
header = r'''import CurvatureFormalization.PhiSecondConcavityData

/-!
# Kernel-checkable replay of the compact `phi'' < 0` certificate

Each chunk is checked using exact rational evaluation of the four reciprocal-
power endpoint formulas, and the exact rational upper-margin tick. The stored
recursive interval tree is compared with the table intervals, so the resulting
root theorem composes table validity, coverage, the EM enclosures, and scalar
soundness. A successful `lake build` is needed before these theorem declarations
can be described as kernel-checked.
-/

namespace CurvatureFormalization

/-- If each 64-row slice and final residual tail passes, every row passes. -/
theorem phi_all_true_of_blocks64 {α : Type} (p : α → Bool) :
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
all_chunk_thms=[]
for index,suffix in enumerate(chunks):
    chunk=f"phiSecondCornerRowsChunk{suffix}"
    # All chunk definitions have 512 records except the final residual chunk.
    length=min(CHUNK_SIZE, 17207-index*CHUNK_SIZE)
    nblocks=length//BLOCK_SIZE
    slice_thms=[]
    for b in range(nblocks):
        name=f"phiSecond_chunk{suffix}_slice{b:02d}_valid"
        slice_thms.append(name)
        lines.append(f"theorem {name} :\n    (({chunk}.drop (64 * {b})).take 64).all phiSecondCornerInputOK = true := by native_decide\n")
    tail=f"phiSecond_chunk{suffix}_tail_valid"
    lines.append(f"theorem {tail} :\n    ({chunk}.drop (64 * {nblocks})).all phiSecondCornerInputOK = true := by native_decide\n")
    chunkthm=f"phiSecond_chunk{suffix}_all_valid"
    all_chunk_thms.append(chunkthm)
    lines.append(f"theorem {chunkthm} : {chunk}.all phiSecondCornerInputOK = true := by\n")
    lines.append(f"  apply phi_all_true_of_blocks64 phiSecondCornerInputOK {chunk} {nblocks}\n")
    lines.append("  · intro i hi\n    interval_cases i\n")
    for thm in slice_thms:
        lines.append(f"    · exact {thm}\n")
    lines.append(f"  · exact {tail}\n\n")

lines.append("theorem phiSecondCornerRows_all_valid : phiSecondCornerRows.all phiSecondCornerInputOK = true := by\n")
lines.append("  simp only [phiSecondCornerRows, List.all_append, " + ", ".join(all_chunk_thms) + "]\n\n")
lines.append("theorem phiSecondCornerRow_valid (r : PhiSecondCornerRecord) (hr : r ∈ phiSecondCornerRows) :\n    PhiSecondCornerRecord.Valid r :=\n  (phiSecondCornerInputCheck_spec_rows phiSecondCornerRows).mp phiSecondCornerRows_all_valid r hr\n\n")
lines.append(r'''/-- Flatten an interval bisection tree into its depth-first leaf sequence. -/
def archiveIntervalLeavesReplay {lo hi : ℚ} :
    ArchiveCertificateData.RationalIntervalBisection lo hi → List (ℚ × ℚ)
  | .leaf a b => [(a, b)]
  | .split left right => archiveIntervalLeavesReplay left ++ archiveIntervalLeavesReplay right

/-- Exact row-to-tree correspondence: every stored corner record is attached to
exactly the corresponding terminal interval in the archived recursive cover. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem phiSecondCornerRows_match_archive :
    phiSecondCornerRows.map (fun r => (r.xLo, r.xHi)) =
      archiveIntervalLeavesReplay ArchiveCertificateData.phiConcavityCompactCover := by
  native_decide

/-- A negative rational endpoint margin transfers to the real endpoint formula. -/
theorem phiSecondCornerRecord_real_margin_neg (r : PhiSecondCornerRecord)
    (hr : PhiSecondCornerRecord.Valid r) :
    BetaCurvature.phiSecondNumeratorEMUpper (r.xLo : ℝ) (r.xHi : ℝ) 20 20 20 20 < 0 :=
  PhiSecondCornerRecord.emMargin_neg r hr

/-- The reciprocal-trigamma derivative model is strictly concave on the complete
compact interval covered by the archived 17,207-leaf certificate. -/
theorem phiSecondSeriesModel_neg_on_compact
    {x : ℝ} (hxLo : ((1 / 20 : ℚ) : ℝ) ≤ x) (hxHi : x ≤ (10 : ℝ)) :
    BetaCurvature.phiSecondSeriesModel x < 0 := by
  have hcover := ArchiveCertificateData.phiConcavityCompactCover_covers_root x hxLo hxHi
  obtain ⟨interval, hleaf, hpointLo, hpointHi⟩ :=
    archive_cover_point_has_interval ArchiveCertificateData.phiConcavityCompactCover hcover
  have hrowMem : (interval.1, interval.2) ∈
      phiSecondCornerRows.map (fun r => (r.xLo, r.xHi)) := by
    rw [phiSecondCornerRows_match_archive]
    exact hleaf
  obtain ⟨r, hrMem, hEq⟩ := List.mem_map.mp hrowMem
  have hrValid := phiSecondCornerRow_valid r hrMem
  rcases Prod.mk.inj_iff.mp hEq with ⟨hrLo, hrHi⟩
  have hrowLo : (r.xLo : ℝ) ≤ x := by simpa [hrLo] using hpointLo
  have hrowHi : x ≤ (r.xHi : ℝ) := by simpa [hrHi] using hpointHi
  have hrPositiveQ : (0 : ℚ) < r.xLo :=
    lt_of_lt_of_le (by norm_num) hrValid.1
  have hrPositive : (0 : ℝ) < (r.xLo : ℝ) := by exact_mod_cast hrPositiveQ
  exact BetaCurvature.phiSecondSeriesModel_neg_of_EM_margin
    hrPositive hrowLo hrowHi 20 20 20 20 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (phiSecondCornerRecord_real_margin_neg r hrValid)

end CurvatureFormalization
''')
REPLAY.write_text(''.join(lines), encoding='utf-8')
print(f"generated {REPLAY} ({REPLAY.stat().st_size:,} bytes)")
print(f"rows=17,207 chunks={len(chunks)} block_size={BLOCK_SIZE} slice_checks={sum(min(CHUNK_SIZE,17207-i*CHUNK_SIZE)//BLOCK_SIZE for i in range(len(chunks)))}")
