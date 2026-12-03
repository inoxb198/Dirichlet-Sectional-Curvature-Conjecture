import CurvatureFormalization.DirectIScalarEndpointAudit

/-!
# Replay all exact rational endpoint certificates in Lean

Every archived row is checked against the exact rational finite-head plus signed
Euler--Maclaurin tail expressions at N₂=N₃=20.  These row checks prove all four
corner-enclosure obligations required by `SeriesScalarPositivityLeaf`, not just
the separate positive-margin arithmetic.  The analytic soundness of the endpoint
formulas comes from `SeriesModel` and `SharpTailEnclosures`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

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

theorem mid100_chunk000_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk000.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk000_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk000.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk000_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk000.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk000_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk000.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk000_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk000.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk000_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk000.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk000_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk000.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk000_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk000.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk000_endpoint_tail_valid :
    (mid100.mid100RowsChunk000.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk000_endpoint_inputs_valid : mid100.mid100RowsChunk000.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk000 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk000_endpoint_slice00_valid
    · exact mid100_chunk000_endpoint_slice01_valid
    · exact mid100_chunk000_endpoint_slice02_valid
    · exact mid100_chunk000_endpoint_slice03_valid
    · exact mid100_chunk000_endpoint_slice04_valid
    · exact mid100_chunk000_endpoint_slice05_valid
    · exact mid100_chunk000_endpoint_slice06_valid
    · exact mid100_chunk000_endpoint_slice07_valid
  · exact mid100_chunk000_endpoint_tail_valid

theorem mid100_chunk001_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk001.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk001_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk001.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk001_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk001.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk001_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk001.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk001_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk001.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk001_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk001.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk001_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk001.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk001_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk001.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk001_endpoint_tail_valid :
    (mid100.mid100RowsChunk001.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk001_endpoint_inputs_valid : mid100.mid100RowsChunk001.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk001 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk001_endpoint_slice00_valid
    · exact mid100_chunk001_endpoint_slice01_valid
    · exact mid100_chunk001_endpoint_slice02_valid
    · exact mid100_chunk001_endpoint_slice03_valid
    · exact mid100_chunk001_endpoint_slice04_valid
    · exact mid100_chunk001_endpoint_slice05_valid
    · exact mid100_chunk001_endpoint_slice06_valid
    · exact mid100_chunk001_endpoint_slice07_valid
  · exact mid100_chunk001_endpoint_tail_valid

theorem mid100_chunk002_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk002.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk002_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk002.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk002_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk002.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk002_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk002.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk002_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk002.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk002_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk002.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk002_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk002.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk002_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk002.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk002_endpoint_tail_valid :
    (mid100.mid100RowsChunk002.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk002_endpoint_inputs_valid : mid100.mid100RowsChunk002.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk002 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk002_endpoint_slice00_valid
    · exact mid100_chunk002_endpoint_slice01_valid
    · exact mid100_chunk002_endpoint_slice02_valid
    · exact mid100_chunk002_endpoint_slice03_valid
    · exact mid100_chunk002_endpoint_slice04_valid
    · exact mid100_chunk002_endpoint_slice05_valid
    · exact mid100_chunk002_endpoint_slice06_valid
    · exact mid100_chunk002_endpoint_slice07_valid
  · exact mid100_chunk002_endpoint_tail_valid

theorem mid100_chunk003_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk003.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk003_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk003.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk003_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk003.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk003_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk003.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk003_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk003.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk003_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk003.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk003_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk003.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk003_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk003.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk003_endpoint_tail_valid :
    (mid100.mid100RowsChunk003.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk003_endpoint_inputs_valid : mid100.mid100RowsChunk003.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk003 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk003_endpoint_slice00_valid
    · exact mid100_chunk003_endpoint_slice01_valid
    · exact mid100_chunk003_endpoint_slice02_valid
    · exact mid100_chunk003_endpoint_slice03_valid
    · exact mid100_chunk003_endpoint_slice04_valid
    · exact mid100_chunk003_endpoint_slice05_valid
    · exact mid100_chunk003_endpoint_slice06_valid
    · exact mid100_chunk003_endpoint_slice07_valid
  · exact mid100_chunk003_endpoint_tail_valid

theorem mid100_chunk004_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk004.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk004_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk004.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk004_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk004.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk004_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk004.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk004_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk004.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk004_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk004.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk004_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk004.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk004_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk004.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk004_endpoint_tail_valid :
    (mid100.mid100RowsChunk004.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk004_endpoint_inputs_valid : mid100.mid100RowsChunk004.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk004 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk004_endpoint_slice00_valid
    · exact mid100_chunk004_endpoint_slice01_valid
    · exact mid100_chunk004_endpoint_slice02_valid
    · exact mid100_chunk004_endpoint_slice03_valid
    · exact mid100_chunk004_endpoint_slice04_valid
    · exact mid100_chunk004_endpoint_slice05_valid
    · exact mid100_chunk004_endpoint_slice06_valid
    · exact mid100_chunk004_endpoint_slice07_valid
  · exact mid100_chunk004_endpoint_tail_valid

theorem mid100_chunk005_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk005.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk005_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk005.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk005_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk005.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk005_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk005.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk005_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk005.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk005_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk005.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk005_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk005.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk005_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk005.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk005_endpoint_tail_valid :
    (mid100.mid100RowsChunk005.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk005_endpoint_inputs_valid : mid100.mid100RowsChunk005.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk005 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk005_endpoint_slice00_valid
    · exact mid100_chunk005_endpoint_slice01_valid
    · exact mid100_chunk005_endpoint_slice02_valid
    · exact mid100_chunk005_endpoint_slice03_valid
    · exact mid100_chunk005_endpoint_slice04_valid
    · exact mid100_chunk005_endpoint_slice05_valid
    · exact mid100_chunk005_endpoint_slice06_valid
    · exact mid100_chunk005_endpoint_slice07_valid
  · exact mid100_chunk005_endpoint_tail_valid

theorem mid100_chunk006_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk006.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk006_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk006.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk006_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk006.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk006_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk006.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk006_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk006.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk006_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk006.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk006_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk006.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk006_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk006.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk006_endpoint_tail_valid :
    (mid100.mid100RowsChunk006.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk006_endpoint_inputs_valid : mid100.mid100RowsChunk006.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk006 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk006_endpoint_slice00_valid
    · exact mid100_chunk006_endpoint_slice01_valid
    · exact mid100_chunk006_endpoint_slice02_valid
    · exact mid100_chunk006_endpoint_slice03_valid
    · exact mid100_chunk006_endpoint_slice04_valid
    · exact mid100_chunk006_endpoint_slice05_valid
    · exact mid100_chunk006_endpoint_slice06_valid
    · exact mid100_chunk006_endpoint_slice07_valid
  · exact mid100_chunk006_endpoint_tail_valid

theorem mid100_chunk007_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk007.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk007_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk007.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk007_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk007.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk007_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk007.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk007_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk007.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk007_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk007.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk007_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk007.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk007_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk007.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk007_endpoint_tail_valid :
    (mid100.mid100RowsChunk007.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk007_endpoint_inputs_valid : mid100.mid100RowsChunk007.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk007 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk007_endpoint_slice00_valid
    · exact mid100_chunk007_endpoint_slice01_valid
    · exact mid100_chunk007_endpoint_slice02_valid
    · exact mid100_chunk007_endpoint_slice03_valid
    · exact mid100_chunk007_endpoint_slice04_valid
    · exact mid100_chunk007_endpoint_slice05_valid
    · exact mid100_chunk007_endpoint_slice06_valid
    · exact mid100_chunk007_endpoint_slice07_valid
  · exact mid100_chunk007_endpoint_tail_valid

theorem mid100_chunk008_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk008.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk008_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk008.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk008_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk008.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk008_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk008.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk008_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk008.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk008_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk008.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk008_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk008.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk008_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk008.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk008_endpoint_tail_valid :
    (mid100.mid100RowsChunk008.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk008_endpoint_inputs_valid : mid100.mid100RowsChunk008.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk008 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk008_endpoint_slice00_valid
    · exact mid100_chunk008_endpoint_slice01_valid
    · exact mid100_chunk008_endpoint_slice02_valid
    · exact mid100_chunk008_endpoint_slice03_valid
    · exact mid100_chunk008_endpoint_slice04_valid
    · exact mid100_chunk008_endpoint_slice05_valid
    · exact mid100_chunk008_endpoint_slice06_valid
    · exact mid100_chunk008_endpoint_slice07_valid
  · exact mid100_chunk008_endpoint_tail_valid

theorem mid100_chunk009_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk009.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk009_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk009.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk009_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk009.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk009_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk009.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk009_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk009.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk009_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk009.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk009_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk009.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk009_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk009.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk009_endpoint_tail_valid :
    (mid100.mid100RowsChunk009.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk009_endpoint_inputs_valid : mid100.mid100RowsChunk009.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk009 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk009_endpoint_slice00_valid
    · exact mid100_chunk009_endpoint_slice01_valid
    · exact mid100_chunk009_endpoint_slice02_valid
    · exact mid100_chunk009_endpoint_slice03_valid
    · exact mid100_chunk009_endpoint_slice04_valid
    · exact mid100_chunk009_endpoint_slice05_valid
    · exact mid100_chunk009_endpoint_slice06_valid
    · exact mid100_chunk009_endpoint_slice07_valid
  · exact mid100_chunk009_endpoint_tail_valid

theorem mid100_chunk010_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk010.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk010_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk010.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk010_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk010.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk010_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk010.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk010_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk010.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk010_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk010.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk010_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk010.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk010_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk010.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk010_endpoint_tail_valid :
    (mid100.mid100RowsChunk010.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk010_endpoint_inputs_valid : mid100.mid100RowsChunk010.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk010 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk010_endpoint_slice00_valid
    · exact mid100_chunk010_endpoint_slice01_valid
    · exact mid100_chunk010_endpoint_slice02_valid
    · exact mid100_chunk010_endpoint_slice03_valid
    · exact mid100_chunk010_endpoint_slice04_valid
    · exact mid100_chunk010_endpoint_slice05_valid
    · exact mid100_chunk010_endpoint_slice06_valid
    · exact mid100_chunk010_endpoint_slice07_valid
  · exact mid100_chunk010_endpoint_tail_valid

theorem mid100_chunk011_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk011.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk011_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk011.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk011_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk011.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk011_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk011.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk011_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk011.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk011_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk011.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk011_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk011.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk011_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk011.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk011_endpoint_tail_valid :
    (mid100.mid100RowsChunk011.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk011_endpoint_inputs_valid : mid100.mid100RowsChunk011.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk011 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk011_endpoint_slice00_valid
    · exact mid100_chunk011_endpoint_slice01_valid
    · exact mid100_chunk011_endpoint_slice02_valid
    · exact mid100_chunk011_endpoint_slice03_valid
    · exact mid100_chunk011_endpoint_slice04_valid
    · exact mid100_chunk011_endpoint_slice05_valid
    · exact mid100_chunk011_endpoint_slice06_valid
    · exact mid100_chunk011_endpoint_slice07_valid
  · exact mid100_chunk011_endpoint_tail_valid

theorem mid100_chunk012_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk012.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk012_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk012.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk012_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk012.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk012_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk012.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk012_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk012.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk012_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk012.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk012_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk012.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk012_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk012.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk012_endpoint_tail_valid :
    (mid100.mid100RowsChunk012.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk012_endpoint_inputs_valid : mid100.mid100RowsChunk012.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk012 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk012_endpoint_slice00_valid
    · exact mid100_chunk012_endpoint_slice01_valid
    · exact mid100_chunk012_endpoint_slice02_valid
    · exact mid100_chunk012_endpoint_slice03_valid
    · exact mid100_chunk012_endpoint_slice04_valid
    · exact mid100_chunk012_endpoint_slice05_valid
    · exact mid100_chunk012_endpoint_slice06_valid
    · exact mid100_chunk012_endpoint_slice07_valid
  · exact mid100_chunk012_endpoint_tail_valid

theorem mid100_chunk013_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk013.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk013_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk013.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk013_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk013.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk013_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk013.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk013_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk013.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk013_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk013.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk013_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk013.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk013_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk013.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk013_endpoint_tail_valid :
    (mid100.mid100RowsChunk013.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk013_endpoint_inputs_valid : mid100.mid100RowsChunk013.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk013 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk013_endpoint_slice00_valid
    · exact mid100_chunk013_endpoint_slice01_valid
    · exact mid100_chunk013_endpoint_slice02_valid
    · exact mid100_chunk013_endpoint_slice03_valid
    · exact mid100_chunk013_endpoint_slice04_valid
    · exact mid100_chunk013_endpoint_slice05_valid
    · exact mid100_chunk013_endpoint_slice06_valid
    · exact mid100_chunk013_endpoint_slice07_valid
  · exact mid100_chunk013_endpoint_tail_valid

theorem mid100_chunk014_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk014.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk014_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk014.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk014_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk014.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk014_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk014.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk014_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk014.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk014_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk014.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk014_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk014.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk014_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk014.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk014_endpoint_tail_valid :
    (mid100.mid100RowsChunk014.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk014_endpoint_inputs_valid : mid100.mid100RowsChunk014.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk014 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk014_endpoint_slice00_valid
    · exact mid100_chunk014_endpoint_slice01_valid
    · exact mid100_chunk014_endpoint_slice02_valid
    · exact mid100_chunk014_endpoint_slice03_valid
    · exact mid100_chunk014_endpoint_slice04_valid
    · exact mid100_chunk014_endpoint_slice05_valid
    · exact mid100_chunk014_endpoint_slice06_valid
    · exact mid100_chunk014_endpoint_slice07_valid
  · exact mid100_chunk014_endpoint_tail_valid

theorem mid100_chunk015_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk015.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk015_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk015.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk015_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk015.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk015_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk015.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk015_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk015.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk015_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk015.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk015_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk015.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk015_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk015.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk015_endpoint_tail_valid :
    (mid100.mid100RowsChunk015.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk015_endpoint_inputs_valid : mid100.mid100RowsChunk015.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk015 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk015_endpoint_slice00_valid
    · exact mid100_chunk015_endpoint_slice01_valid
    · exact mid100_chunk015_endpoint_slice02_valid
    · exact mid100_chunk015_endpoint_slice03_valid
    · exact mid100_chunk015_endpoint_slice04_valid
    · exact mid100_chunk015_endpoint_slice05_valid
    · exact mid100_chunk015_endpoint_slice06_valid
    · exact mid100_chunk015_endpoint_slice07_valid
  · exact mid100_chunk015_endpoint_tail_valid

theorem mid100_chunk016_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk016.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk016_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk016.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk016_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk016.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk016_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk016.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk016_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk016.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk016_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk016.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk016_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk016.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk016_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk016.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk016_endpoint_tail_valid :
    (mid100.mid100RowsChunk016.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk016_endpoint_inputs_valid : mid100.mid100RowsChunk016.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk016 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk016_endpoint_slice00_valid
    · exact mid100_chunk016_endpoint_slice01_valid
    · exact mid100_chunk016_endpoint_slice02_valid
    · exact mid100_chunk016_endpoint_slice03_valid
    · exact mid100_chunk016_endpoint_slice04_valid
    · exact mid100_chunk016_endpoint_slice05_valid
    · exact mid100_chunk016_endpoint_slice06_valid
    · exact mid100_chunk016_endpoint_slice07_valid
  · exact mid100_chunk016_endpoint_tail_valid

theorem mid100_chunk017_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk017.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk017_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk017.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk017_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk017.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk017_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk017.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk017_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk017.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk017_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk017.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk017_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk017.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk017_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk017.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk017_endpoint_tail_valid :
    (mid100.mid100RowsChunk017.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk017_endpoint_inputs_valid : mid100.mid100RowsChunk017.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk017 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk017_endpoint_slice00_valid
    · exact mid100_chunk017_endpoint_slice01_valid
    · exact mid100_chunk017_endpoint_slice02_valid
    · exact mid100_chunk017_endpoint_slice03_valid
    · exact mid100_chunk017_endpoint_slice04_valid
    · exact mid100_chunk017_endpoint_slice05_valid
    · exact mid100_chunk017_endpoint_slice06_valid
    · exact mid100_chunk017_endpoint_slice07_valid
  · exact mid100_chunk017_endpoint_tail_valid

theorem mid100_chunk018_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk018.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk018_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk018.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk018_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk018.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk018_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk018.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk018_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk018.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk018_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk018.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk018_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk018.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk018_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk018.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk018_endpoint_tail_valid :
    (mid100.mid100RowsChunk018.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk018_endpoint_inputs_valid : mid100.mid100RowsChunk018.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk018 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk018_endpoint_slice00_valid
    · exact mid100_chunk018_endpoint_slice01_valid
    · exact mid100_chunk018_endpoint_slice02_valid
    · exact mid100_chunk018_endpoint_slice03_valid
    · exact mid100_chunk018_endpoint_slice04_valid
    · exact mid100_chunk018_endpoint_slice05_valid
    · exact mid100_chunk018_endpoint_slice06_valid
    · exact mid100_chunk018_endpoint_slice07_valid
  · exact mid100_chunk018_endpoint_tail_valid

theorem mid100_chunk019_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk019.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk019_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk019.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk019_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk019.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk019_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk019.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk019_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk019.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk019_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk019.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk019_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk019.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk019_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk019.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk019_endpoint_tail_valid :
    (mid100.mid100RowsChunk019.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk019_endpoint_inputs_valid : mid100.mid100RowsChunk019.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk019 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk019_endpoint_slice00_valid
    · exact mid100_chunk019_endpoint_slice01_valid
    · exact mid100_chunk019_endpoint_slice02_valid
    · exact mid100_chunk019_endpoint_slice03_valid
    · exact mid100_chunk019_endpoint_slice04_valid
    · exact mid100_chunk019_endpoint_slice05_valid
    · exact mid100_chunk019_endpoint_slice06_valid
    · exact mid100_chunk019_endpoint_slice07_valid
  · exact mid100_chunk019_endpoint_tail_valid

theorem mid100_chunk020_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk020.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk020_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk020.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk020_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk020.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk020_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk020.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk020_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk020.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk020_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk020.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk020_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk020.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk020_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk020.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk020_endpoint_tail_valid :
    (mid100.mid100RowsChunk020.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk020_endpoint_inputs_valid : mid100.mid100RowsChunk020.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk020 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk020_endpoint_slice00_valid
    · exact mid100_chunk020_endpoint_slice01_valid
    · exact mid100_chunk020_endpoint_slice02_valid
    · exact mid100_chunk020_endpoint_slice03_valid
    · exact mid100_chunk020_endpoint_slice04_valid
    · exact mid100_chunk020_endpoint_slice05_valid
    · exact mid100_chunk020_endpoint_slice06_valid
    · exact mid100_chunk020_endpoint_slice07_valid
  · exact mid100_chunk020_endpoint_tail_valid

theorem mid100_chunk021_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk021.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk021_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk021.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk021_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk021.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk021_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk021.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk021_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk021.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk021_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk021.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk021_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk021.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk021_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk021.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk021_endpoint_tail_valid :
    (mid100.mid100RowsChunk021.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk021_endpoint_inputs_valid : mid100.mid100RowsChunk021.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk021 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk021_endpoint_slice00_valid
    · exact mid100_chunk021_endpoint_slice01_valid
    · exact mid100_chunk021_endpoint_slice02_valid
    · exact mid100_chunk021_endpoint_slice03_valid
    · exact mid100_chunk021_endpoint_slice04_valid
    · exact mid100_chunk021_endpoint_slice05_valid
    · exact mid100_chunk021_endpoint_slice06_valid
    · exact mid100_chunk021_endpoint_slice07_valid
  · exact mid100_chunk021_endpoint_tail_valid

theorem mid100_chunk022_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk022.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk022_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk022.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk022_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk022.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk022_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk022.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk022_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk022.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk022_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk022.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk022_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk022.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk022_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk022.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk022_endpoint_tail_valid :
    (mid100.mid100RowsChunk022.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk022_endpoint_inputs_valid : mid100.mid100RowsChunk022.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk022 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk022_endpoint_slice00_valid
    · exact mid100_chunk022_endpoint_slice01_valid
    · exact mid100_chunk022_endpoint_slice02_valid
    · exact mid100_chunk022_endpoint_slice03_valid
    · exact mid100_chunk022_endpoint_slice04_valid
    · exact mid100_chunk022_endpoint_slice05_valid
    · exact mid100_chunk022_endpoint_slice06_valid
    · exact mid100_chunk022_endpoint_slice07_valid
  · exact mid100_chunk022_endpoint_tail_valid

theorem mid100_chunk023_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk023.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk023_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk023.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk023_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk023.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk023_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk023.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk023_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk023.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk023_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk023.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk023_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk023.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk023_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk023.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk023_endpoint_tail_valid :
    (mid100.mid100RowsChunk023.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk023_endpoint_inputs_valid : mid100.mid100RowsChunk023.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk023 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk023_endpoint_slice00_valid
    · exact mid100_chunk023_endpoint_slice01_valid
    · exact mid100_chunk023_endpoint_slice02_valid
    · exact mid100_chunk023_endpoint_slice03_valid
    · exact mid100_chunk023_endpoint_slice04_valid
    · exact mid100_chunk023_endpoint_slice05_valid
    · exact mid100_chunk023_endpoint_slice06_valid
    · exact mid100_chunk023_endpoint_slice07_valid
  · exact mid100_chunk023_endpoint_tail_valid

theorem mid100_chunk024_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk024.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk024_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk024.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk024_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk024.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk024_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk024.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk024_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk024.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk024_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk024.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk024_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk024.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk024_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk024.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk024_endpoint_tail_valid :
    (mid100.mid100RowsChunk024.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk024_endpoint_inputs_valid : mid100.mid100RowsChunk024.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk024 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk024_endpoint_slice00_valid
    · exact mid100_chunk024_endpoint_slice01_valid
    · exact mid100_chunk024_endpoint_slice02_valid
    · exact mid100_chunk024_endpoint_slice03_valid
    · exact mid100_chunk024_endpoint_slice04_valid
    · exact mid100_chunk024_endpoint_slice05_valid
    · exact mid100_chunk024_endpoint_slice06_valid
    · exact mid100_chunk024_endpoint_slice07_valid
  · exact mid100_chunk024_endpoint_tail_valid

theorem mid100_chunk025_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk025.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk025_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk025.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk025_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk025.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk025_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk025.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk025_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk025.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk025_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk025.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk025_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk025.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk025_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk025.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk025_endpoint_tail_valid :
    (mid100.mid100RowsChunk025.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk025_endpoint_inputs_valid : mid100.mid100RowsChunk025.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk025 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk025_endpoint_slice00_valid
    · exact mid100_chunk025_endpoint_slice01_valid
    · exact mid100_chunk025_endpoint_slice02_valid
    · exact mid100_chunk025_endpoint_slice03_valid
    · exact mid100_chunk025_endpoint_slice04_valid
    · exact mid100_chunk025_endpoint_slice05_valid
    · exact mid100_chunk025_endpoint_slice06_valid
    · exact mid100_chunk025_endpoint_slice07_valid
  · exact mid100_chunk025_endpoint_tail_valid

theorem mid100_chunk026_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk026.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk026_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk026.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk026_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk026.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk026_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk026.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk026_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk026.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk026_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk026.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk026_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk026.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk026_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk026.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk026_endpoint_tail_valid :
    (mid100.mid100RowsChunk026.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk026_endpoint_inputs_valid : mid100.mid100RowsChunk026.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk026 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk026_endpoint_slice00_valid
    · exact mid100_chunk026_endpoint_slice01_valid
    · exact mid100_chunk026_endpoint_slice02_valid
    · exact mid100_chunk026_endpoint_slice03_valid
    · exact mid100_chunk026_endpoint_slice04_valid
    · exact mid100_chunk026_endpoint_slice05_valid
    · exact mid100_chunk026_endpoint_slice06_valid
    · exact mid100_chunk026_endpoint_slice07_valid
  · exact mid100_chunk026_endpoint_tail_valid

theorem mid100_chunk027_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk027.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk027_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk027.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk027_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk027.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk027_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk027.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk027_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk027.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk027_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk027.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk027_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk027.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk027_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk027.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk027_endpoint_tail_valid :
    (mid100.mid100RowsChunk027.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk027_endpoint_inputs_valid : mid100.mid100RowsChunk027.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk027 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk027_endpoint_slice00_valid
    · exact mid100_chunk027_endpoint_slice01_valid
    · exact mid100_chunk027_endpoint_slice02_valid
    · exact mid100_chunk027_endpoint_slice03_valid
    · exact mid100_chunk027_endpoint_slice04_valid
    · exact mid100_chunk027_endpoint_slice05_valid
    · exact mid100_chunk027_endpoint_slice06_valid
    · exact mid100_chunk027_endpoint_slice07_valid
  · exact mid100_chunk027_endpoint_tail_valid

theorem mid100_chunk028_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk028.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk028_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk028.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk028_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk028.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk028_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk028.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk028_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk028.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk028_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk028.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk028_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk028.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk028_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk028.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk028_endpoint_tail_valid :
    (mid100.mid100RowsChunk028.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk028_endpoint_inputs_valid : mid100.mid100RowsChunk028.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk028 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk028_endpoint_slice00_valid
    · exact mid100_chunk028_endpoint_slice01_valid
    · exact mid100_chunk028_endpoint_slice02_valid
    · exact mid100_chunk028_endpoint_slice03_valid
    · exact mid100_chunk028_endpoint_slice04_valid
    · exact mid100_chunk028_endpoint_slice05_valid
    · exact mid100_chunk028_endpoint_slice06_valid
    · exact mid100_chunk028_endpoint_slice07_valid
  · exact mid100_chunk028_endpoint_tail_valid

theorem mid100_chunk029_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk029.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk029_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk029.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk029_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk029.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk029_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk029.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk029_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk029.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk029_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk029.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk029_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk029.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk029_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk029.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk029_endpoint_tail_valid :
    (mid100.mid100RowsChunk029.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk029_endpoint_inputs_valid : mid100.mid100RowsChunk029.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk029 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk029_endpoint_slice00_valid
    · exact mid100_chunk029_endpoint_slice01_valid
    · exact mid100_chunk029_endpoint_slice02_valid
    · exact mid100_chunk029_endpoint_slice03_valid
    · exact mid100_chunk029_endpoint_slice04_valid
    · exact mid100_chunk029_endpoint_slice05_valid
    · exact mid100_chunk029_endpoint_slice06_valid
    · exact mid100_chunk029_endpoint_slice07_valid
  · exact mid100_chunk029_endpoint_tail_valid

theorem mid100_chunk030_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk030.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk030_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk030.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk030_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk030.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk030_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk030.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk030_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk030.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk030_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk030.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk030_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk030.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk030_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk030.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk030_endpoint_tail_valid :
    (mid100.mid100RowsChunk030.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk030_endpoint_inputs_valid : mid100.mid100RowsChunk030.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk030 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk030_endpoint_slice00_valid
    · exact mid100_chunk030_endpoint_slice01_valid
    · exact mid100_chunk030_endpoint_slice02_valid
    · exact mid100_chunk030_endpoint_slice03_valid
    · exact mid100_chunk030_endpoint_slice04_valid
    · exact mid100_chunk030_endpoint_slice05_valid
    · exact mid100_chunk030_endpoint_slice06_valid
    · exact mid100_chunk030_endpoint_slice07_valid
  · exact mid100_chunk030_endpoint_tail_valid

theorem mid100_chunk031_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk031.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk031_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk031.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk031_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk031.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk031_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk031.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk031_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk031.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk031_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk031.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk031_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk031.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk031_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk031.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk031_endpoint_tail_valid :
    (mid100.mid100RowsChunk031.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk031_endpoint_inputs_valid : mid100.mid100RowsChunk031.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk031 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk031_endpoint_slice00_valid
    · exact mid100_chunk031_endpoint_slice01_valid
    · exact mid100_chunk031_endpoint_slice02_valid
    · exact mid100_chunk031_endpoint_slice03_valid
    · exact mid100_chunk031_endpoint_slice04_valid
    · exact mid100_chunk031_endpoint_slice05_valid
    · exact mid100_chunk031_endpoint_slice06_valid
    · exact mid100_chunk031_endpoint_slice07_valid
  · exact mid100_chunk031_endpoint_tail_valid

theorem mid100_chunk032_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk032.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk032_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk032.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk032_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk032.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk032_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk032.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk032_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk032.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk032_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk032.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk032_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk032.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk032_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk032.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk032_endpoint_tail_valid :
    (mid100.mid100RowsChunk032.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk032_endpoint_inputs_valid : mid100.mid100RowsChunk032.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk032 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk032_endpoint_slice00_valid
    · exact mid100_chunk032_endpoint_slice01_valid
    · exact mid100_chunk032_endpoint_slice02_valid
    · exact mid100_chunk032_endpoint_slice03_valid
    · exact mid100_chunk032_endpoint_slice04_valid
    · exact mid100_chunk032_endpoint_slice05_valid
    · exact mid100_chunk032_endpoint_slice06_valid
    · exact mid100_chunk032_endpoint_slice07_valid
  · exact mid100_chunk032_endpoint_tail_valid

theorem mid100_chunk033_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk033.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk033_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk033.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk033_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk033.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk033_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk033.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk033_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk033.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk033_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk033.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk033_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk033.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk033_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk033.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk033_endpoint_tail_valid :
    (mid100.mid100RowsChunk033.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk033_endpoint_inputs_valid : mid100.mid100RowsChunk033.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk033 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk033_endpoint_slice00_valid
    · exact mid100_chunk033_endpoint_slice01_valid
    · exact mid100_chunk033_endpoint_slice02_valid
    · exact mid100_chunk033_endpoint_slice03_valid
    · exact mid100_chunk033_endpoint_slice04_valid
    · exact mid100_chunk033_endpoint_slice05_valid
    · exact mid100_chunk033_endpoint_slice06_valid
    · exact mid100_chunk033_endpoint_slice07_valid
  · exact mid100_chunk033_endpoint_tail_valid

theorem mid100_chunk034_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk034.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk034_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk034.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk034_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk034.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk034_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk034.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk034_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk034.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk034_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk034.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk034_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk034.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk034_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk034.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk034_endpoint_tail_valid :
    (mid100.mid100RowsChunk034.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk034_endpoint_inputs_valid : mid100.mid100RowsChunk034.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk034 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk034_endpoint_slice00_valid
    · exact mid100_chunk034_endpoint_slice01_valid
    · exact mid100_chunk034_endpoint_slice02_valid
    · exact mid100_chunk034_endpoint_slice03_valid
    · exact mid100_chunk034_endpoint_slice04_valid
    · exact mid100_chunk034_endpoint_slice05_valid
    · exact mid100_chunk034_endpoint_slice06_valid
    · exact mid100_chunk034_endpoint_slice07_valid
  · exact mid100_chunk034_endpoint_tail_valid

theorem mid100_chunk035_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk035.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk035_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk035.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk035_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk035.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk035_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk035.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk035_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk035.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk035_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk035.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk035_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk035.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk035_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk035.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk035_endpoint_tail_valid :
    (mid100.mid100RowsChunk035.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk035_endpoint_inputs_valid : mid100.mid100RowsChunk035.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk035 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk035_endpoint_slice00_valid
    · exact mid100_chunk035_endpoint_slice01_valid
    · exact mid100_chunk035_endpoint_slice02_valid
    · exact mid100_chunk035_endpoint_slice03_valid
    · exact mid100_chunk035_endpoint_slice04_valid
    · exact mid100_chunk035_endpoint_slice05_valid
    · exact mid100_chunk035_endpoint_slice06_valid
    · exact mid100_chunk035_endpoint_slice07_valid
  · exact mid100_chunk035_endpoint_tail_valid

theorem mid100_chunk036_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk036.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk036_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk036.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk036_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk036.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk036_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk036.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk036_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk036.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk036_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk036.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk036_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk036.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk036_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk036.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk036_endpoint_tail_valid :
    (mid100.mid100RowsChunk036.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk036_endpoint_inputs_valid : mid100.mid100RowsChunk036.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk036 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk036_endpoint_slice00_valid
    · exact mid100_chunk036_endpoint_slice01_valid
    · exact mid100_chunk036_endpoint_slice02_valid
    · exact mid100_chunk036_endpoint_slice03_valid
    · exact mid100_chunk036_endpoint_slice04_valid
    · exact mid100_chunk036_endpoint_slice05_valid
    · exact mid100_chunk036_endpoint_slice06_valid
    · exact mid100_chunk036_endpoint_slice07_valid
  · exact mid100_chunk036_endpoint_tail_valid

theorem mid100_chunk037_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk037.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk037_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk037.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk037_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk037.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk037_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk037.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk037_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk037.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk037_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk037.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk037_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk037.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk037_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk037.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk037_endpoint_tail_valid :
    (mid100.mid100RowsChunk037.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk037_endpoint_inputs_valid : mid100.mid100RowsChunk037.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk037 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk037_endpoint_slice00_valid
    · exact mid100_chunk037_endpoint_slice01_valid
    · exact mid100_chunk037_endpoint_slice02_valid
    · exact mid100_chunk037_endpoint_slice03_valid
    · exact mid100_chunk037_endpoint_slice04_valid
    · exact mid100_chunk037_endpoint_slice05_valid
    · exact mid100_chunk037_endpoint_slice06_valid
    · exact mid100_chunk037_endpoint_slice07_valid
  · exact mid100_chunk037_endpoint_tail_valid

theorem mid100_chunk038_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk038.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk038_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk038.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk038_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk038.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk038_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk038.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk038_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk038.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk038_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk038.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk038_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk038.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk038_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk038.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk038_endpoint_tail_valid :
    (mid100.mid100RowsChunk038.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk038_endpoint_inputs_valid : mid100.mid100RowsChunk038.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk038 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk038_endpoint_slice00_valid
    · exact mid100_chunk038_endpoint_slice01_valid
    · exact mid100_chunk038_endpoint_slice02_valid
    · exact mid100_chunk038_endpoint_slice03_valid
    · exact mid100_chunk038_endpoint_slice04_valid
    · exact mid100_chunk038_endpoint_slice05_valid
    · exact mid100_chunk038_endpoint_slice06_valid
    · exact mid100_chunk038_endpoint_slice07_valid
  · exact mid100_chunk038_endpoint_tail_valid

theorem mid100_chunk039_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk039.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk039_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk039.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk039_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk039.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk039_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk039.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk039_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk039.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk039_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk039.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk039_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk039.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk039_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk039.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk039_endpoint_tail_valid :
    (mid100.mid100RowsChunk039.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk039_endpoint_inputs_valid : mid100.mid100RowsChunk039.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk039 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk039_endpoint_slice00_valid
    · exact mid100_chunk039_endpoint_slice01_valid
    · exact mid100_chunk039_endpoint_slice02_valid
    · exact mid100_chunk039_endpoint_slice03_valid
    · exact mid100_chunk039_endpoint_slice04_valid
    · exact mid100_chunk039_endpoint_slice05_valid
    · exact mid100_chunk039_endpoint_slice06_valid
    · exact mid100_chunk039_endpoint_slice07_valid
  · exact mid100_chunk039_endpoint_tail_valid

theorem mid100_chunk040_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk040.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk040_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk040.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk040_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk040.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk040_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk040.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk040_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk040.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk040_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk040.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk040_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk040.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk040_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk040.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk040_endpoint_tail_valid :
    (mid100.mid100RowsChunk040.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk040_endpoint_inputs_valid : mid100.mid100RowsChunk040.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk040 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk040_endpoint_slice00_valid
    · exact mid100_chunk040_endpoint_slice01_valid
    · exact mid100_chunk040_endpoint_slice02_valid
    · exact mid100_chunk040_endpoint_slice03_valid
    · exact mid100_chunk040_endpoint_slice04_valid
    · exact mid100_chunk040_endpoint_slice05_valid
    · exact mid100_chunk040_endpoint_slice06_valid
    · exact mid100_chunk040_endpoint_slice07_valid
  · exact mid100_chunk040_endpoint_tail_valid

theorem mid100_chunk041_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk041.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk041_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk041.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk041_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk041.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk041_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk041.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk041_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk041.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk041_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk041.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk041_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk041.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk041_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk041.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk041_endpoint_tail_valid :
    (mid100.mid100RowsChunk041.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk041_endpoint_inputs_valid : mid100.mid100RowsChunk041.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk041 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk041_endpoint_slice00_valid
    · exact mid100_chunk041_endpoint_slice01_valid
    · exact mid100_chunk041_endpoint_slice02_valid
    · exact mid100_chunk041_endpoint_slice03_valid
    · exact mid100_chunk041_endpoint_slice04_valid
    · exact mid100_chunk041_endpoint_slice05_valid
    · exact mid100_chunk041_endpoint_slice06_valid
    · exact mid100_chunk041_endpoint_slice07_valid
  · exact mid100_chunk041_endpoint_tail_valid

theorem mid100_chunk042_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk042.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk042_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk042.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk042_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk042.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk042_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk042.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk042_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk042.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk042_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk042.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk042_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk042.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk042_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk042.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk042_endpoint_tail_valid :
    (mid100.mid100RowsChunk042.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk042_endpoint_inputs_valid : mid100.mid100RowsChunk042.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk042 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk042_endpoint_slice00_valid
    · exact mid100_chunk042_endpoint_slice01_valid
    · exact mid100_chunk042_endpoint_slice02_valid
    · exact mid100_chunk042_endpoint_slice03_valid
    · exact mid100_chunk042_endpoint_slice04_valid
    · exact mid100_chunk042_endpoint_slice05_valid
    · exact mid100_chunk042_endpoint_slice06_valid
    · exact mid100_chunk042_endpoint_slice07_valid
  · exact mid100_chunk042_endpoint_tail_valid

theorem mid100_chunk043_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk043.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk043_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk043.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk043_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk043.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk043_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk043.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk043_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk043.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk043_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk043.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk043_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk043.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk043_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk043.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk043_endpoint_tail_valid :
    (mid100.mid100RowsChunk043.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk043_endpoint_inputs_valid : mid100.mid100RowsChunk043.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk043 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk043_endpoint_slice00_valid
    · exact mid100_chunk043_endpoint_slice01_valid
    · exact mid100_chunk043_endpoint_slice02_valid
    · exact mid100_chunk043_endpoint_slice03_valid
    · exact mid100_chunk043_endpoint_slice04_valid
    · exact mid100_chunk043_endpoint_slice05_valid
    · exact mid100_chunk043_endpoint_slice06_valid
    · exact mid100_chunk043_endpoint_slice07_valid
  · exact mid100_chunk043_endpoint_tail_valid

theorem mid100_chunk044_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk044.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk044_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk044.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk044_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk044.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk044_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk044.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk044_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk044.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk044_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk044.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk044_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk044.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk044_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk044.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk044_endpoint_tail_valid :
    (mid100.mid100RowsChunk044.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk044_endpoint_inputs_valid : mid100.mid100RowsChunk044.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk044 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk044_endpoint_slice00_valid
    · exact mid100_chunk044_endpoint_slice01_valid
    · exact mid100_chunk044_endpoint_slice02_valid
    · exact mid100_chunk044_endpoint_slice03_valid
    · exact mid100_chunk044_endpoint_slice04_valid
    · exact mid100_chunk044_endpoint_slice05_valid
    · exact mid100_chunk044_endpoint_slice06_valid
    · exact mid100_chunk044_endpoint_slice07_valid
  · exact mid100_chunk044_endpoint_tail_valid

theorem mid100_chunk045_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk045.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk045_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk045.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk045_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk045.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk045_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk045.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk045_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk045.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk045_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk045.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk045_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk045.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk045_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk045.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk045_endpoint_tail_valid :
    (mid100.mid100RowsChunk045.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk045_endpoint_inputs_valid : mid100.mid100RowsChunk045.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk045 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk045_endpoint_slice00_valid
    · exact mid100_chunk045_endpoint_slice01_valid
    · exact mid100_chunk045_endpoint_slice02_valid
    · exact mid100_chunk045_endpoint_slice03_valid
    · exact mid100_chunk045_endpoint_slice04_valid
    · exact mid100_chunk045_endpoint_slice05_valid
    · exact mid100_chunk045_endpoint_slice06_valid
    · exact mid100_chunk045_endpoint_slice07_valid
  · exact mid100_chunk045_endpoint_tail_valid

theorem mid100_chunk046_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk046.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk046_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk046.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk046_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk046.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk046_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk046.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk046_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk046.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk046_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk046.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk046_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk046.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk046_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk046.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk046_endpoint_tail_valid :
    (mid100.mid100RowsChunk046.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk046_endpoint_inputs_valid : mid100.mid100RowsChunk046.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk046 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk046_endpoint_slice00_valid
    · exact mid100_chunk046_endpoint_slice01_valid
    · exact mid100_chunk046_endpoint_slice02_valid
    · exact mid100_chunk046_endpoint_slice03_valid
    · exact mid100_chunk046_endpoint_slice04_valid
    · exact mid100_chunk046_endpoint_slice05_valid
    · exact mid100_chunk046_endpoint_slice06_valid
    · exact mid100_chunk046_endpoint_slice07_valid
  · exact mid100_chunk046_endpoint_tail_valid

theorem mid100_chunk047_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk047.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk047_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk047.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk047_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk047.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk047_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk047.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk047_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk047.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk047_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk047.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk047_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk047.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk047_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk047.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk047_endpoint_tail_valid :
    (mid100.mid100RowsChunk047.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk047_endpoint_inputs_valid : mid100.mid100RowsChunk047.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk047 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk047_endpoint_slice00_valid
    · exact mid100_chunk047_endpoint_slice01_valid
    · exact mid100_chunk047_endpoint_slice02_valid
    · exact mid100_chunk047_endpoint_slice03_valid
    · exact mid100_chunk047_endpoint_slice04_valid
    · exact mid100_chunk047_endpoint_slice05_valid
    · exact mid100_chunk047_endpoint_slice06_valid
    · exact mid100_chunk047_endpoint_slice07_valid
  · exact mid100_chunk047_endpoint_tail_valid

theorem mid100_chunk048_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk048.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk048_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk048.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk048_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk048.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk048_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk048.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk048_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk048.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk048_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk048.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk048_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk048.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk048_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk048.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk048_endpoint_tail_valid :
    (mid100.mid100RowsChunk048.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk048_endpoint_inputs_valid : mid100.mid100RowsChunk048.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk048 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk048_endpoint_slice00_valid
    · exact mid100_chunk048_endpoint_slice01_valid
    · exact mid100_chunk048_endpoint_slice02_valid
    · exact mid100_chunk048_endpoint_slice03_valid
    · exact mid100_chunk048_endpoint_slice04_valid
    · exact mid100_chunk048_endpoint_slice05_valid
    · exact mid100_chunk048_endpoint_slice06_valid
    · exact mid100_chunk048_endpoint_slice07_valid
  · exact mid100_chunk048_endpoint_tail_valid

theorem mid100_chunk049_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk049.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk049_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk049.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk049_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk049.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk049_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk049.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk049_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk049.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk049_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk049.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk049_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk049.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk049_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk049.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk049_endpoint_tail_valid :
    (mid100.mid100RowsChunk049.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk049_endpoint_inputs_valid : mid100.mid100RowsChunk049.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk049 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk049_endpoint_slice00_valid
    · exact mid100_chunk049_endpoint_slice01_valid
    · exact mid100_chunk049_endpoint_slice02_valid
    · exact mid100_chunk049_endpoint_slice03_valid
    · exact mid100_chunk049_endpoint_slice04_valid
    · exact mid100_chunk049_endpoint_slice05_valid
    · exact mid100_chunk049_endpoint_slice06_valid
    · exact mid100_chunk049_endpoint_slice07_valid
  · exact mid100_chunk049_endpoint_tail_valid

theorem mid100_chunk050_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk050.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk050_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk050.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk050_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk050.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk050_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk050.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk050_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk050.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk050_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk050.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk050_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk050.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk050_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk050.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk050_endpoint_tail_valid :
    (mid100.mid100RowsChunk050.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk050_endpoint_inputs_valid : mid100.mid100RowsChunk050.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk050 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk050_endpoint_slice00_valid
    · exact mid100_chunk050_endpoint_slice01_valid
    · exact mid100_chunk050_endpoint_slice02_valid
    · exact mid100_chunk050_endpoint_slice03_valid
    · exact mid100_chunk050_endpoint_slice04_valid
    · exact mid100_chunk050_endpoint_slice05_valid
    · exact mid100_chunk050_endpoint_slice06_valid
    · exact mid100_chunk050_endpoint_slice07_valid
  · exact mid100_chunk050_endpoint_tail_valid

theorem mid100_chunk051_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk051.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk051_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk051.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk051_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk051.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk051_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk051.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk051_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk051.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk051_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk051.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk051_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk051.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk051_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk051.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk051_endpoint_tail_valid :
    (mid100.mid100RowsChunk051.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk051_endpoint_inputs_valid : mid100.mid100RowsChunk051.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk051 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk051_endpoint_slice00_valid
    · exact mid100_chunk051_endpoint_slice01_valid
    · exact mid100_chunk051_endpoint_slice02_valid
    · exact mid100_chunk051_endpoint_slice03_valid
    · exact mid100_chunk051_endpoint_slice04_valid
    · exact mid100_chunk051_endpoint_slice05_valid
    · exact mid100_chunk051_endpoint_slice06_valid
    · exact mid100_chunk051_endpoint_slice07_valid
  · exact mid100_chunk051_endpoint_tail_valid

theorem mid100_chunk052_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk052.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk052_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk052.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk052_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk052.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk052_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk052.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk052_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk052.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk052_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk052.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk052_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk052.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk052_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk052.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk052_endpoint_tail_valid :
    (mid100.mid100RowsChunk052.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk052_endpoint_inputs_valid : mid100.mid100RowsChunk052.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk052 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk052_endpoint_slice00_valid
    · exact mid100_chunk052_endpoint_slice01_valid
    · exact mid100_chunk052_endpoint_slice02_valid
    · exact mid100_chunk052_endpoint_slice03_valid
    · exact mid100_chunk052_endpoint_slice04_valid
    · exact mid100_chunk052_endpoint_slice05_valid
    · exact mid100_chunk052_endpoint_slice06_valid
    · exact mid100_chunk052_endpoint_slice07_valid
  · exact mid100_chunk052_endpoint_tail_valid

theorem mid100_chunk053_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk053.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk053_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk053.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk053_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk053.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk053_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk053.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk053_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk053.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk053_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk053.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk053_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk053.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk053_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk053.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk053_endpoint_tail_valid :
    (mid100.mid100RowsChunk053.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk053_endpoint_inputs_valid : mid100.mid100RowsChunk053.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk053 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk053_endpoint_slice00_valid
    · exact mid100_chunk053_endpoint_slice01_valid
    · exact mid100_chunk053_endpoint_slice02_valid
    · exact mid100_chunk053_endpoint_slice03_valid
    · exact mid100_chunk053_endpoint_slice04_valid
    · exact mid100_chunk053_endpoint_slice05_valid
    · exact mid100_chunk053_endpoint_slice06_valid
    · exact mid100_chunk053_endpoint_slice07_valid
  · exact mid100_chunk053_endpoint_tail_valid

theorem mid100_chunk054_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk054.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk054_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk054.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk054_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk054.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk054_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk054.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk054_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk054.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk054_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk054.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk054_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk054.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk054_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk054.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk054_endpoint_tail_valid :
    (mid100.mid100RowsChunk054.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk054_endpoint_inputs_valid : mid100.mid100RowsChunk054.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk054 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk054_endpoint_slice00_valid
    · exact mid100_chunk054_endpoint_slice01_valid
    · exact mid100_chunk054_endpoint_slice02_valid
    · exact mid100_chunk054_endpoint_slice03_valid
    · exact mid100_chunk054_endpoint_slice04_valid
    · exact mid100_chunk054_endpoint_slice05_valid
    · exact mid100_chunk054_endpoint_slice06_valid
    · exact mid100_chunk054_endpoint_slice07_valid
  · exact mid100_chunk054_endpoint_tail_valid

theorem mid100_chunk055_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk055.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk055_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk055.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk055_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk055.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk055_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk055.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk055_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk055.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk055_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk055.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk055_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk055.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk055_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk055.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk055_endpoint_tail_valid :
    (mid100.mid100RowsChunk055.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk055_endpoint_inputs_valid : mid100.mid100RowsChunk055.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk055 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk055_endpoint_slice00_valid
    · exact mid100_chunk055_endpoint_slice01_valid
    · exact mid100_chunk055_endpoint_slice02_valid
    · exact mid100_chunk055_endpoint_slice03_valid
    · exact mid100_chunk055_endpoint_slice04_valid
    · exact mid100_chunk055_endpoint_slice05_valid
    · exact mid100_chunk055_endpoint_slice06_valid
    · exact mid100_chunk055_endpoint_slice07_valid
  · exact mid100_chunk055_endpoint_tail_valid

theorem mid100_chunk056_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk056.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk056_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk056.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk056_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk056.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk056_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk056.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk056_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk056.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk056_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk056.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk056_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk056.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk056_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk056.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk056_endpoint_tail_valid :
    (mid100.mid100RowsChunk056.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk056_endpoint_inputs_valid : mid100.mid100RowsChunk056.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk056 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk056_endpoint_slice00_valid
    · exact mid100_chunk056_endpoint_slice01_valid
    · exact mid100_chunk056_endpoint_slice02_valid
    · exact mid100_chunk056_endpoint_slice03_valid
    · exact mid100_chunk056_endpoint_slice04_valid
    · exact mid100_chunk056_endpoint_slice05_valid
    · exact mid100_chunk056_endpoint_slice06_valid
    · exact mid100_chunk056_endpoint_slice07_valid
  · exact mid100_chunk056_endpoint_tail_valid

theorem mid100_chunk057_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk057.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk057_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk057.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk057_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk057.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk057_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk057.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk057_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk057.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk057_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk057.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk057_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk057.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk057_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk057.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk057_endpoint_tail_valid :
    (mid100.mid100RowsChunk057.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk057_endpoint_inputs_valid : mid100.mid100RowsChunk057.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk057 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk057_endpoint_slice00_valid
    · exact mid100_chunk057_endpoint_slice01_valid
    · exact mid100_chunk057_endpoint_slice02_valid
    · exact mid100_chunk057_endpoint_slice03_valid
    · exact mid100_chunk057_endpoint_slice04_valid
    · exact mid100_chunk057_endpoint_slice05_valid
    · exact mid100_chunk057_endpoint_slice06_valid
    · exact mid100_chunk057_endpoint_slice07_valid
  · exact mid100_chunk057_endpoint_tail_valid

theorem mid100_chunk058_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk058.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk058_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk058.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk058_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk058.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk058_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk058.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk058_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk058.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk058_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk058.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk058_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk058.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk058_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk058.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk058_endpoint_tail_valid :
    (mid100.mid100RowsChunk058.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk058_endpoint_inputs_valid : mid100.mid100RowsChunk058.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk058 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk058_endpoint_slice00_valid
    · exact mid100_chunk058_endpoint_slice01_valid
    · exact mid100_chunk058_endpoint_slice02_valid
    · exact mid100_chunk058_endpoint_slice03_valid
    · exact mid100_chunk058_endpoint_slice04_valid
    · exact mid100_chunk058_endpoint_slice05_valid
    · exact mid100_chunk058_endpoint_slice06_valid
    · exact mid100_chunk058_endpoint_slice07_valid
  · exact mid100_chunk058_endpoint_tail_valid

theorem mid100_chunk059_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk059.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk059_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk059.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk059_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk059.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk059_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk059.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk059_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk059.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk059_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk059.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk059_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk059.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk059_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk059.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk059_endpoint_tail_valid :
    (mid100.mid100RowsChunk059.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk059_endpoint_inputs_valid : mid100.mid100RowsChunk059.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk059 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk059_endpoint_slice00_valid
    · exact mid100_chunk059_endpoint_slice01_valid
    · exact mid100_chunk059_endpoint_slice02_valid
    · exact mid100_chunk059_endpoint_slice03_valid
    · exact mid100_chunk059_endpoint_slice04_valid
    · exact mid100_chunk059_endpoint_slice05_valid
    · exact mid100_chunk059_endpoint_slice06_valid
    · exact mid100_chunk059_endpoint_slice07_valid
  · exact mid100_chunk059_endpoint_tail_valid

theorem mid100_chunk060_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk060.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk060_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk060.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk060_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk060.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk060_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk060.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk060_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk060.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk060_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk060.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk060_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk060.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk060_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk060.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk060_endpoint_tail_valid :
    (mid100.mid100RowsChunk060.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk060_endpoint_inputs_valid : mid100.mid100RowsChunk060.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk060 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk060_endpoint_slice00_valid
    · exact mid100_chunk060_endpoint_slice01_valid
    · exact mid100_chunk060_endpoint_slice02_valid
    · exact mid100_chunk060_endpoint_slice03_valid
    · exact mid100_chunk060_endpoint_slice04_valid
    · exact mid100_chunk060_endpoint_slice05_valid
    · exact mid100_chunk060_endpoint_slice06_valid
    · exact mid100_chunk060_endpoint_slice07_valid
  · exact mid100_chunk060_endpoint_tail_valid

theorem mid100_chunk061_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk061.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk061_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk061.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk061_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk061.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk061_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk061.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk061_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk061.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk061_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk061.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk061_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk061.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk061_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk061.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk061_endpoint_tail_valid :
    (mid100.mid100RowsChunk061.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk061_endpoint_inputs_valid : mid100.mid100RowsChunk061.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk061 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk061_endpoint_slice00_valid
    · exact mid100_chunk061_endpoint_slice01_valid
    · exact mid100_chunk061_endpoint_slice02_valid
    · exact mid100_chunk061_endpoint_slice03_valid
    · exact mid100_chunk061_endpoint_slice04_valid
    · exact mid100_chunk061_endpoint_slice05_valid
    · exact mid100_chunk061_endpoint_slice06_valid
    · exact mid100_chunk061_endpoint_slice07_valid
  · exact mid100_chunk061_endpoint_tail_valid

theorem mid100_chunk062_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk062.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk062_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk062.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk062_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk062.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk062_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk062.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk062_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk062.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk062_endpoint_slice05_valid :
    ((mid100.mid100RowsChunk062.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk062_endpoint_slice06_valid :
    ((mid100.mid100RowsChunk062.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk062_endpoint_slice07_valid :
    ((mid100.mid100RowsChunk062.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk062_endpoint_tail_valid :
    (mid100.mid100RowsChunk062.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk062_endpoint_inputs_valid : mid100.mid100RowsChunk062.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk062 8
  · intro i hi
    interval_cases i
    · exact mid100_chunk062_endpoint_slice00_valid
    · exact mid100_chunk062_endpoint_slice01_valid
    · exact mid100_chunk062_endpoint_slice02_valid
    · exact mid100_chunk062_endpoint_slice03_valid
    · exact mid100_chunk062_endpoint_slice04_valid
    · exact mid100_chunk062_endpoint_slice05_valid
    · exact mid100_chunk062_endpoint_slice06_valid
    · exact mid100_chunk062_endpoint_slice07_valid
  · exact mid100_chunk062_endpoint_tail_valid

theorem mid100_chunk063_endpoint_slice00_valid :
    ((mid100.mid100RowsChunk063.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk063_endpoint_slice01_valid :
    ((mid100.mid100RowsChunk063.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk063_endpoint_slice02_valid :
    ((mid100.mid100RowsChunk063.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk063_endpoint_slice03_valid :
    ((mid100.mid100RowsChunk063.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk063_endpoint_slice04_valid :
    ((mid100.mid100RowsChunk063.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk063_endpoint_tail_valid :
    (mid100.mid100RowsChunk063.drop (64 * 5)).all directIScalarEndpointInputOK = true := by native_decide
theorem mid100_chunk063_endpoint_inputs_valid : mid100.mid100RowsChunk063.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK mid100.mid100RowsChunk063 5
  · intro i hi
    interval_cases i
    · exact mid100_chunk063_endpoint_slice00_valid
    · exact mid100_chunk063_endpoint_slice01_valid
    · exact mid100_chunk063_endpoint_slice02_valid
    · exact mid100_chunk063_endpoint_slice03_valid
    · exact mid100_chunk063_endpoint_slice04_valid
  · exact mid100_chunk063_endpoint_tail_valid

theorem mid100Rows_all_endpoint_inputs_valid : mid100.mid100Rows.all directIScalarEndpointInputOK = true := by
  simp only [mid100.mid100Rows, List.all_append, mid100_chunk000_endpoint_inputs_valid, mid100_chunk001_endpoint_inputs_valid, mid100_chunk002_endpoint_inputs_valid, mid100_chunk003_endpoint_inputs_valid, mid100_chunk004_endpoint_inputs_valid, mid100_chunk005_endpoint_inputs_valid, mid100_chunk006_endpoint_inputs_valid, mid100_chunk007_endpoint_inputs_valid, mid100_chunk008_endpoint_inputs_valid, mid100_chunk009_endpoint_inputs_valid, mid100_chunk010_endpoint_inputs_valid, mid100_chunk011_endpoint_inputs_valid, mid100_chunk012_endpoint_inputs_valid, mid100_chunk013_endpoint_inputs_valid, mid100_chunk014_endpoint_inputs_valid, mid100_chunk015_endpoint_inputs_valid, mid100_chunk016_endpoint_inputs_valid, mid100_chunk017_endpoint_inputs_valid, mid100_chunk018_endpoint_inputs_valid, mid100_chunk019_endpoint_inputs_valid, mid100_chunk020_endpoint_inputs_valid, mid100_chunk021_endpoint_inputs_valid, mid100_chunk022_endpoint_inputs_valid, mid100_chunk023_endpoint_inputs_valid, mid100_chunk024_endpoint_inputs_valid, mid100_chunk025_endpoint_inputs_valid, mid100_chunk026_endpoint_inputs_valid, mid100_chunk027_endpoint_inputs_valid, mid100_chunk028_endpoint_inputs_valid, mid100_chunk029_endpoint_inputs_valid, mid100_chunk030_endpoint_inputs_valid, mid100_chunk031_endpoint_inputs_valid, mid100_chunk032_endpoint_inputs_valid, mid100_chunk033_endpoint_inputs_valid, mid100_chunk034_endpoint_inputs_valid, mid100_chunk035_endpoint_inputs_valid, mid100_chunk036_endpoint_inputs_valid, mid100_chunk037_endpoint_inputs_valid, mid100_chunk038_endpoint_inputs_valid, mid100_chunk039_endpoint_inputs_valid, mid100_chunk040_endpoint_inputs_valid, mid100_chunk041_endpoint_inputs_valid, mid100_chunk042_endpoint_inputs_valid, mid100_chunk043_endpoint_inputs_valid, mid100_chunk044_endpoint_inputs_valid, mid100_chunk045_endpoint_inputs_valid, mid100_chunk046_endpoint_inputs_valid, mid100_chunk047_endpoint_inputs_valid, mid100_chunk048_endpoint_inputs_valid, mid100_chunk049_endpoint_inputs_valid, mid100_chunk050_endpoint_inputs_valid, mid100_chunk051_endpoint_inputs_valid, mid100_chunk052_endpoint_inputs_valid, mid100_chunk053_endpoint_inputs_valid, mid100_chunk054_endpoint_inputs_valid, mid100_chunk055_endpoint_inputs_valid, mid100_chunk056_endpoint_inputs_valid, mid100_chunk057_endpoint_inputs_valid, mid100_chunk058_endpoint_inputs_valid, mid100_chunk059_endpoint_inputs_valid, mid100_chunk060_endpoint_inputs_valid, mid100_chunk061_endpoint_inputs_valid, mid100_chunk062_endpoint_inputs_valid, mid100_chunk063_endpoint_inputs_valid, Bool.and_self]

theorem mid100Rows_endpoint_inputs_satisfy_bounds : ∀ r ∈ mid100.mid100Rows,
    DirectIScalarBoxGeometry r ∧ DirectIScalarEndpointBounds r := by
  exact (directIScalarEndpointInputCheck_spec_rows mid100.mid100Rows).mp mid100Rows_all_endpoint_inputs_valid

theorem a005_chunk000_endpoint_slice00_valid :
    ((a005.a005RowsChunk000.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk000_endpoint_slice01_valid :
    ((a005.a005RowsChunk000.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk000_endpoint_slice02_valid :
    ((a005.a005RowsChunk000.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk000_endpoint_slice03_valid :
    ((a005.a005RowsChunk000.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk000_endpoint_slice04_valid :
    ((a005.a005RowsChunk000.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk000_endpoint_slice05_valid :
    ((a005.a005RowsChunk000.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk000_endpoint_slice06_valid :
    ((a005.a005RowsChunk000.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk000_endpoint_slice07_valid :
    ((a005.a005RowsChunk000.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk000_endpoint_tail_valid :
    (a005.a005RowsChunk000.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk000_endpoint_inputs_valid : a005.a005RowsChunk000.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk000 8
  · intro i hi
    interval_cases i
    · exact a005_chunk000_endpoint_slice00_valid
    · exact a005_chunk000_endpoint_slice01_valid
    · exact a005_chunk000_endpoint_slice02_valid
    · exact a005_chunk000_endpoint_slice03_valid
    · exact a005_chunk000_endpoint_slice04_valid
    · exact a005_chunk000_endpoint_slice05_valid
    · exact a005_chunk000_endpoint_slice06_valid
    · exact a005_chunk000_endpoint_slice07_valid
  · exact a005_chunk000_endpoint_tail_valid

theorem a005_chunk001_endpoint_slice00_valid :
    ((a005.a005RowsChunk001.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk001_endpoint_slice01_valid :
    ((a005.a005RowsChunk001.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk001_endpoint_slice02_valid :
    ((a005.a005RowsChunk001.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk001_endpoint_slice03_valid :
    ((a005.a005RowsChunk001.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk001_endpoint_slice04_valid :
    ((a005.a005RowsChunk001.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk001_endpoint_slice05_valid :
    ((a005.a005RowsChunk001.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk001_endpoint_slice06_valid :
    ((a005.a005RowsChunk001.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk001_endpoint_slice07_valid :
    ((a005.a005RowsChunk001.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk001_endpoint_tail_valid :
    (a005.a005RowsChunk001.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk001_endpoint_inputs_valid : a005.a005RowsChunk001.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk001 8
  · intro i hi
    interval_cases i
    · exact a005_chunk001_endpoint_slice00_valid
    · exact a005_chunk001_endpoint_slice01_valid
    · exact a005_chunk001_endpoint_slice02_valid
    · exact a005_chunk001_endpoint_slice03_valid
    · exact a005_chunk001_endpoint_slice04_valid
    · exact a005_chunk001_endpoint_slice05_valid
    · exact a005_chunk001_endpoint_slice06_valid
    · exact a005_chunk001_endpoint_slice07_valid
  · exact a005_chunk001_endpoint_tail_valid

theorem a005_chunk002_endpoint_slice00_valid :
    ((a005.a005RowsChunk002.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk002_endpoint_slice01_valid :
    ((a005.a005RowsChunk002.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk002_endpoint_slice02_valid :
    ((a005.a005RowsChunk002.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk002_endpoint_slice03_valid :
    ((a005.a005RowsChunk002.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk002_endpoint_slice04_valid :
    ((a005.a005RowsChunk002.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk002_endpoint_slice05_valid :
    ((a005.a005RowsChunk002.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk002_endpoint_slice06_valid :
    ((a005.a005RowsChunk002.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk002_endpoint_slice07_valid :
    ((a005.a005RowsChunk002.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk002_endpoint_tail_valid :
    (a005.a005RowsChunk002.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk002_endpoint_inputs_valid : a005.a005RowsChunk002.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk002 8
  · intro i hi
    interval_cases i
    · exact a005_chunk002_endpoint_slice00_valid
    · exact a005_chunk002_endpoint_slice01_valid
    · exact a005_chunk002_endpoint_slice02_valid
    · exact a005_chunk002_endpoint_slice03_valid
    · exact a005_chunk002_endpoint_slice04_valid
    · exact a005_chunk002_endpoint_slice05_valid
    · exact a005_chunk002_endpoint_slice06_valid
    · exact a005_chunk002_endpoint_slice07_valid
  · exact a005_chunk002_endpoint_tail_valid

theorem a005_chunk003_endpoint_slice00_valid :
    ((a005.a005RowsChunk003.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk003_endpoint_slice01_valid :
    ((a005.a005RowsChunk003.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk003_endpoint_slice02_valid :
    ((a005.a005RowsChunk003.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk003_endpoint_slice03_valid :
    ((a005.a005RowsChunk003.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk003_endpoint_slice04_valid :
    ((a005.a005RowsChunk003.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk003_endpoint_slice05_valid :
    ((a005.a005RowsChunk003.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk003_endpoint_slice06_valid :
    ((a005.a005RowsChunk003.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk003_endpoint_slice07_valid :
    ((a005.a005RowsChunk003.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk003_endpoint_tail_valid :
    (a005.a005RowsChunk003.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk003_endpoint_inputs_valid : a005.a005RowsChunk003.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk003 8
  · intro i hi
    interval_cases i
    · exact a005_chunk003_endpoint_slice00_valid
    · exact a005_chunk003_endpoint_slice01_valid
    · exact a005_chunk003_endpoint_slice02_valid
    · exact a005_chunk003_endpoint_slice03_valid
    · exact a005_chunk003_endpoint_slice04_valid
    · exact a005_chunk003_endpoint_slice05_valid
    · exact a005_chunk003_endpoint_slice06_valid
    · exact a005_chunk003_endpoint_slice07_valid
  · exact a005_chunk003_endpoint_tail_valid

theorem a005_chunk004_endpoint_slice00_valid :
    ((a005.a005RowsChunk004.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk004_endpoint_slice01_valid :
    ((a005.a005RowsChunk004.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk004_endpoint_slice02_valid :
    ((a005.a005RowsChunk004.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk004_endpoint_slice03_valid :
    ((a005.a005RowsChunk004.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk004_endpoint_slice04_valid :
    ((a005.a005RowsChunk004.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk004_endpoint_slice05_valid :
    ((a005.a005RowsChunk004.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk004_endpoint_slice06_valid :
    ((a005.a005RowsChunk004.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk004_endpoint_slice07_valid :
    ((a005.a005RowsChunk004.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk004_endpoint_tail_valid :
    (a005.a005RowsChunk004.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk004_endpoint_inputs_valid : a005.a005RowsChunk004.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk004 8
  · intro i hi
    interval_cases i
    · exact a005_chunk004_endpoint_slice00_valid
    · exact a005_chunk004_endpoint_slice01_valid
    · exact a005_chunk004_endpoint_slice02_valid
    · exact a005_chunk004_endpoint_slice03_valid
    · exact a005_chunk004_endpoint_slice04_valid
    · exact a005_chunk004_endpoint_slice05_valid
    · exact a005_chunk004_endpoint_slice06_valid
    · exact a005_chunk004_endpoint_slice07_valid
  · exact a005_chunk004_endpoint_tail_valid

theorem a005_chunk005_endpoint_slice00_valid :
    ((a005.a005RowsChunk005.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk005_endpoint_slice01_valid :
    ((a005.a005RowsChunk005.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk005_endpoint_slice02_valid :
    ((a005.a005RowsChunk005.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk005_endpoint_slice03_valid :
    ((a005.a005RowsChunk005.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk005_endpoint_slice04_valid :
    ((a005.a005RowsChunk005.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk005_endpoint_slice05_valid :
    ((a005.a005RowsChunk005.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk005_endpoint_slice06_valid :
    ((a005.a005RowsChunk005.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk005_endpoint_slice07_valid :
    ((a005.a005RowsChunk005.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk005_endpoint_tail_valid :
    (a005.a005RowsChunk005.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk005_endpoint_inputs_valid : a005.a005RowsChunk005.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk005 8
  · intro i hi
    interval_cases i
    · exact a005_chunk005_endpoint_slice00_valid
    · exact a005_chunk005_endpoint_slice01_valid
    · exact a005_chunk005_endpoint_slice02_valid
    · exact a005_chunk005_endpoint_slice03_valid
    · exact a005_chunk005_endpoint_slice04_valid
    · exact a005_chunk005_endpoint_slice05_valid
    · exact a005_chunk005_endpoint_slice06_valid
    · exact a005_chunk005_endpoint_slice07_valid
  · exact a005_chunk005_endpoint_tail_valid

theorem a005_chunk006_endpoint_slice00_valid :
    ((a005.a005RowsChunk006.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk006_endpoint_slice01_valid :
    ((a005.a005RowsChunk006.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk006_endpoint_slice02_valid :
    ((a005.a005RowsChunk006.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk006_endpoint_slice03_valid :
    ((a005.a005RowsChunk006.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk006_endpoint_slice04_valid :
    ((a005.a005RowsChunk006.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk006_endpoint_slice05_valid :
    ((a005.a005RowsChunk006.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk006_endpoint_slice06_valid :
    ((a005.a005RowsChunk006.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk006_endpoint_slice07_valid :
    ((a005.a005RowsChunk006.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk006_endpoint_tail_valid :
    (a005.a005RowsChunk006.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk006_endpoint_inputs_valid : a005.a005RowsChunk006.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk006 8
  · intro i hi
    interval_cases i
    · exact a005_chunk006_endpoint_slice00_valid
    · exact a005_chunk006_endpoint_slice01_valid
    · exact a005_chunk006_endpoint_slice02_valid
    · exact a005_chunk006_endpoint_slice03_valid
    · exact a005_chunk006_endpoint_slice04_valid
    · exact a005_chunk006_endpoint_slice05_valid
    · exact a005_chunk006_endpoint_slice06_valid
    · exact a005_chunk006_endpoint_slice07_valid
  · exact a005_chunk006_endpoint_tail_valid

theorem a005_chunk007_endpoint_slice00_valid :
    ((a005.a005RowsChunk007.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk007_endpoint_slice01_valid :
    ((a005.a005RowsChunk007.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk007_endpoint_slice02_valid :
    ((a005.a005RowsChunk007.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk007_endpoint_slice03_valid :
    ((a005.a005RowsChunk007.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk007_endpoint_slice04_valid :
    ((a005.a005RowsChunk007.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk007_endpoint_slice05_valid :
    ((a005.a005RowsChunk007.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk007_endpoint_slice06_valid :
    ((a005.a005RowsChunk007.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk007_endpoint_slice07_valid :
    ((a005.a005RowsChunk007.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk007_endpoint_tail_valid :
    (a005.a005RowsChunk007.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk007_endpoint_inputs_valid : a005.a005RowsChunk007.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk007 8
  · intro i hi
    interval_cases i
    · exact a005_chunk007_endpoint_slice00_valid
    · exact a005_chunk007_endpoint_slice01_valid
    · exact a005_chunk007_endpoint_slice02_valid
    · exact a005_chunk007_endpoint_slice03_valid
    · exact a005_chunk007_endpoint_slice04_valid
    · exact a005_chunk007_endpoint_slice05_valid
    · exact a005_chunk007_endpoint_slice06_valid
    · exact a005_chunk007_endpoint_slice07_valid
  · exact a005_chunk007_endpoint_tail_valid

theorem a005_chunk008_endpoint_slice00_valid :
    ((a005.a005RowsChunk008.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk008_endpoint_slice01_valid :
    ((a005.a005RowsChunk008.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk008_endpoint_slice02_valid :
    ((a005.a005RowsChunk008.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk008_endpoint_slice03_valid :
    ((a005.a005RowsChunk008.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk008_endpoint_slice04_valid :
    ((a005.a005RowsChunk008.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk008_endpoint_slice05_valid :
    ((a005.a005RowsChunk008.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk008_endpoint_slice06_valid :
    ((a005.a005RowsChunk008.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk008_endpoint_slice07_valid :
    ((a005.a005RowsChunk008.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk008_endpoint_tail_valid :
    (a005.a005RowsChunk008.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk008_endpoint_inputs_valid : a005.a005RowsChunk008.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk008 8
  · intro i hi
    interval_cases i
    · exact a005_chunk008_endpoint_slice00_valid
    · exact a005_chunk008_endpoint_slice01_valid
    · exact a005_chunk008_endpoint_slice02_valid
    · exact a005_chunk008_endpoint_slice03_valid
    · exact a005_chunk008_endpoint_slice04_valid
    · exact a005_chunk008_endpoint_slice05_valid
    · exact a005_chunk008_endpoint_slice06_valid
    · exact a005_chunk008_endpoint_slice07_valid
  · exact a005_chunk008_endpoint_tail_valid

theorem a005_chunk009_endpoint_slice00_valid :
    ((a005.a005RowsChunk009.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk009_endpoint_slice01_valid :
    ((a005.a005RowsChunk009.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk009_endpoint_slice02_valid :
    ((a005.a005RowsChunk009.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk009_endpoint_slice03_valid :
    ((a005.a005RowsChunk009.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk009_endpoint_slice04_valid :
    ((a005.a005RowsChunk009.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk009_endpoint_slice05_valid :
    ((a005.a005RowsChunk009.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk009_endpoint_slice06_valid :
    ((a005.a005RowsChunk009.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk009_endpoint_slice07_valid :
    ((a005.a005RowsChunk009.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk009_endpoint_tail_valid :
    (a005.a005RowsChunk009.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk009_endpoint_inputs_valid : a005.a005RowsChunk009.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk009 8
  · intro i hi
    interval_cases i
    · exact a005_chunk009_endpoint_slice00_valid
    · exact a005_chunk009_endpoint_slice01_valid
    · exact a005_chunk009_endpoint_slice02_valid
    · exact a005_chunk009_endpoint_slice03_valid
    · exact a005_chunk009_endpoint_slice04_valid
    · exact a005_chunk009_endpoint_slice05_valid
    · exact a005_chunk009_endpoint_slice06_valid
    · exact a005_chunk009_endpoint_slice07_valid
  · exact a005_chunk009_endpoint_tail_valid

theorem a005_chunk010_endpoint_slice00_valid :
    ((a005.a005RowsChunk010.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk010_endpoint_slice01_valid :
    ((a005.a005RowsChunk010.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk010_endpoint_slice02_valid :
    ((a005.a005RowsChunk010.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk010_endpoint_slice03_valid :
    ((a005.a005RowsChunk010.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk010_endpoint_slice04_valid :
    ((a005.a005RowsChunk010.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk010_endpoint_slice05_valid :
    ((a005.a005RowsChunk010.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk010_endpoint_slice06_valid :
    ((a005.a005RowsChunk010.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk010_endpoint_slice07_valid :
    ((a005.a005RowsChunk010.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk010_endpoint_tail_valid :
    (a005.a005RowsChunk010.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk010_endpoint_inputs_valid : a005.a005RowsChunk010.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk010 8
  · intro i hi
    interval_cases i
    · exact a005_chunk010_endpoint_slice00_valid
    · exact a005_chunk010_endpoint_slice01_valid
    · exact a005_chunk010_endpoint_slice02_valid
    · exact a005_chunk010_endpoint_slice03_valid
    · exact a005_chunk010_endpoint_slice04_valid
    · exact a005_chunk010_endpoint_slice05_valid
    · exact a005_chunk010_endpoint_slice06_valid
    · exact a005_chunk010_endpoint_slice07_valid
  · exact a005_chunk010_endpoint_tail_valid

theorem a005_chunk011_endpoint_slice00_valid :
    ((a005.a005RowsChunk011.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk011_endpoint_slice01_valid :
    ((a005.a005RowsChunk011.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk011_endpoint_slice02_valid :
    ((a005.a005RowsChunk011.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk011_endpoint_slice03_valid :
    ((a005.a005RowsChunk011.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk011_endpoint_slice04_valid :
    ((a005.a005RowsChunk011.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk011_endpoint_slice05_valid :
    ((a005.a005RowsChunk011.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk011_endpoint_slice06_valid :
    ((a005.a005RowsChunk011.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk011_endpoint_slice07_valid :
    ((a005.a005RowsChunk011.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk011_endpoint_tail_valid :
    (a005.a005RowsChunk011.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk011_endpoint_inputs_valid : a005.a005RowsChunk011.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk011 8
  · intro i hi
    interval_cases i
    · exact a005_chunk011_endpoint_slice00_valid
    · exact a005_chunk011_endpoint_slice01_valid
    · exact a005_chunk011_endpoint_slice02_valid
    · exact a005_chunk011_endpoint_slice03_valid
    · exact a005_chunk011_endpoint_slice04_valid
    · exact a005_chunk011_endpoint_slice05_valid
    · exact a005_chunk011_endpoint_slice06_valid
    · exact a005_chunk011_endpoint_slice07_valid
  · exact a005_chunk011_endpoint_tail_valid

theorem a005_chunk012_endpoint_slice00_valid :
    ((a005.a005RowsChunk012.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk012_endpoint_slice01_valid :
    ((a005.a005RowsChunk012.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk012_endpoint_slice02_valid :
    ((a005.a005RowsChunk012.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk012_endpoint_slice03_valid :
    ((a005.a005RowsChunk012.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk012_endpoint_slice04_valid :
    ((a005.a005RowsChunk012.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk012_endpoint_slice05_valid :
    ((a005.a005RowsChunk012.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk012_endpoint_slice06_valid :
    ((a005.a005RowsChunk012.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk012_endpoint_slice07_valid :
    ((a005.a005RowsChunk012.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk012_endpoint_tail_valid :
    (a005.a005RowsChunk012.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk012_endpoint_inputs_valid : a005.a005RowsChunk012.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk012 8
  · intro i hi
    interval_cases i
    · exact a005_chunk012_endpoint_slice00_valid
    · exact a005_chunk012_endpoint_slice01_valid
    · exact a005_chunk012_endpoint_slice02_valid
    · exact a005_chunk012_endpoint_slice03_valid
    · exact a005_chunk012_endpoint_slice04_valid
    · exact a005_chunk012_endpoint_slice05_valid
    · exact a005_chunk012_endpoint_slice06_valid
    · exact a005_chunk012_endpoint_slice07_valid
  · exact a005_chunk012_endpoint_tail_valid

theorem a005_chunk013_endpoint_slice00_valid :
    ((a005.a005RowsChunk013.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk013_endpoint_slice01_valid :
    ((a005.a005RowsChunk013.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk013_endpoint_slice02_valid :
    ((a005.a005RowsChunk013.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk013_endpoint_slice03_valid :
    ((a005.a005RowsChunk013.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk013_endpoint_slice04_valid :
    ((a005.a005RowsChunk013.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk013_endpoint_slice05_valid :
    ((a005.a005RowsChunk013.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk013_endpoint_slice06_valid :
    ((a005.a005RowsChunk013.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk013_endpoint_slice07_valid :
    ((a005.a005RowsChunk013.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk013_endpoint_tail_valid :
    (a005.a005RowsChunk013.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk013_endpoint_inputs_valid : a005.a005RowsChunk013.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk013 8
  · intro i hi
    interval_cases i
    · exact a005_chunk013_endpoint_slice00_valid
    · exact a005_chunk013_endpoint_slice01_valid
    · exact a005_chunk013_endpoint_slice02_valid
    · exact a005_chunk013_endpoint_slice03_valid
    · exact a005_chunk013_endpoint_slice04_valid
    · exact a005_chunk013_endpoint_slice05_valid
    · exact a005_chunk013_endpoint_slice06_valid
    · exact a005_chunk013_endpoint_slice07_valid
  · exact a005_chunk013_endpoint_tail_valid

theorem a005_chunk014_endpoint_slice00_valid :
    ((a005.a005RowsChunk014.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk014_endpoint_slice01_valid :
    ((a005.a005RowsChunk014.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk014_endpoint_slice02_valid :
    ((a005.a005RowsChunk014.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk014_endpoint_slice03_valid :
    ((a005.a005RowsChunk014.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk014_endpoint_slice04_valid :
    ((a005.a005RowsChunk014.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk014_endpoint_slice05_valid :
    ((a005.a005RowsChunk014.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk014_endpoint_slice06_valid :
    ((a005.a005RowsChunk014.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk014_endpoint_slice07_valid :
    ((a005.a005RowsChunk014.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk014_endpoint_tail_valid :
    (a005.a005RowsChunk014.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk014_endpoint_inputs_valid : a005.a005RowsChunk014.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk014 8
  · intro i hi
    interval_cases i
    · exact a005_chunk014_endpoint_slice00_valid
    · exact a005_chunk014_endpoint_slice01_valid
    · exact a005_chunk014_endpoint_slice02_valid
    · exact a005_chunk014_endpoint_slice03_valid
    · exact a005_chunk014_endpoint_slice04_valid
    · exact a005_chunk014_endpoint_slice05_valid
    · exact a005_chunk014_endpoint_slice06_valid
    · exact a005_chunk014_endpoint_slice07_valid
  · exact a005_chunk014_endpoint_tail_valid

theorem a005_chunk015_endpoint_slice00_valid :
    ((a005.a005RowsChunk015.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk015_endpoint_slice01_valid :
    ((a005.a005RowsChunk015.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk015_endpoint_slice02_valid :
    ((a005.a005RowsChunk015.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk015_endpoint_slice03_valid :
    ((a005.a005RowsChunk015.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk015_endpoint_slice04_valid :
    ((a005.a005RowsChunk015.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk015_endpoint_slice05_valid :
    ((a005.a005RowsChunk015.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk015_endpoint_slice06_valid :
    ((a005.a005RowsChunk015.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk015_endpoint_slice07_valid :
    ((a005.a005RowsChunk015.drop (64 * 7)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk015_endpoint_tail_valid :
    (a005.a005RowsChunk015.drop (64 * 8)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk015_endpoint_inputs_valid : a005.a005RowsChunk015.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk015 8
  · intro i hi
    interval_cases i
    · exact a005_chunk015_endpoint_slice00_valid
    · exact a005_chunk015_endpoint_slice01_valid
    · exact a005_chunk015_endpoint_slice02_valid
    · exact a005_chunk015_endpoint_slice03_valid
    · exact a005_chunk015_endpoint_slice04_valid
    · exact a005_chunk015_endpoint_slice05_valid
    · exact a005_chunk015_endpoint_slice06_valid
    · exact a005_chunk015_endpoint_slice07_valid
  · exact a005_chunk015_endpoint_tail_valid

theorem a005_chunk016_endpoint_slice00_valid :
    ((a005.a005RowsChunk016.drop (64 * 0)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk016_endpoint_slice01_valid :
    ((a005.a005RowsChunk016.drop (64 * 1)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk016_endpoint_slice02_valid :
    ((a005.a005RowsChunk016.drop (64 * 2)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk016_endpoint_slice03_valid :
    ((a005.a005RowsChunk016.drop (64 * 3)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk016_endpoint_slice04_valid :
    ((a005.a005RowsChunk016.drop (64 * 4)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk016_endpoint_slice05_valid :
    ((a005.a005RowsChunk016.drop (64 * 5)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk016_endpoint_slice06_valid :
    ((a005.a005RowsChunk016.drop (64 * 6)).take 64).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk016_endpoint_tail_valid :
    (a005.a005RowsChunk016.drop (64 * 7)).all directIScalarEndpointInputOK = true := by native_decide
theorem a005_chunk016_endpoint_inputs_valid : a005.a005RowsChunk016.all directIScalarEndpointInputOK = true := by
  apply all_true_of_blocks64 directIScalarEndpointInputOK a005.a005RowsChunk016 7
  · intro i hi
    interval_cases i
    · exact a005_chunk016_endpoint_slice00_valid
    · exact a005_chunk016_endpoint_slice01_valid
    · exact a005_chunk016_endpoint_slice02_valid
    · exact a005_chunk016_endpoint_slice03_valid
    · exact a005_chunk016_endpoint_slice04_valid
    · exact a005_chunk016_endpoint_slice05_valid
    · exact a005_chunk016_endpoint_slice06_valid
  · exact a005_chunk016_endpoint_tail_valid

theorem a005Rows_all_endpoint_inputs_valid : a005.a005Rows.all directIScalarEndpointInputOK = true := by
  simp only [a005.a005Rows, List.all_append, a005_chunk000_endpoint_inputs_valid, a005_chunk001_endpoint_inputs_valid, a005_chunk002_endpoint_inputs_valid, a005_chunk003_endpoint_inputs_valid, a005_chunk004_endpoint_inputs_valid, a005_chunk005_endpoint_inputs_valid, a005_chunk006_endpoint_inputs_valid, a005_chunk007_endpoint_inputs_valid, a005_chunk008_endpoint_inputs_valid, a005_chunk009_endpoint_inputs_valid, a005_chunk010_endpoint_inputs_valid, a005_chunk011_endpoint_inputs_valid, a005_chunk012_endpoint_inputs_valid, a005_chunk013_endpoint_inputs_valid, a005_chunk014_endpoint_inputs_valid, a005_chunk015_endpoint_inputs_valid, a005_chunk016_endpoint_inputs_valid, Bool.and_self]

theorem a005Rows_endpoint_inputs_satisfy_bounds : ∀ r ∈ a005.a005Rows,
    DirectIScalarBoxGeometry r ∧ DirectIScalarEndpointBounds r := by
  exact (directIScalarEndpointInputCheck_spec_rows a005.a005Rows).mp a005Rows_all_endpoint_inputs_valid

/-- A point in the region of an archived recursive bisection tree belongs to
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
  have hcover := ArchiveCertificateData.auxiliaryIMid100Cover_covers_root
    a b haLo haHi hbLo hbHi
  obtain ⟨leaf, hleaf, hpoint⟩ := archive_cover_point_has_leaf
    ArchiveCertificateData.auxiliaryIMid100Cover hcover
  have hmemRowsBox : leaf ∈ mid100.mid100RowsBoxes := by
    rw [mid100.mid100Rows_boxes_match_archive]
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
  have hcover := ArchiveCertificateData.auxiliaryIA005Cover_covers_root
    a b haLo haHi hbLo hbHi
  obtain ⟨leaf, hleaf, hpoint⟩ := archive_cover_point_has_leaf
    ArchiveCertificateData.auxiliaryIA005Cover hcover
  have hmemRowsBox : leaf ∈ a005.a005RowsBoxes := by
    rw [a005.a005Rows_boxes_match_archive]
    exact hleaf
  obtain ⟨r, hr, hboxEq⟩ := List.mem_map.mp hmemRowsBox
  subst leaf
  have hm : DirectIScalarCornerRecord.ValidMargin r :=
    a005.a005Rows_records_have_positive_margins r hr
  obtain ⟨hg, he⟩ := a005Rows_endpoint_inputs_satisfy_bounds r hr
  exact directIScalarLeaf_positive r hm hg he a b hpoint

end CurvatureFormalization
