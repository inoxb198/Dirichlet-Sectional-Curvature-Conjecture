import CurvatureFormalization.PhiSecondConcavityData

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

theorem phiSecond_chunk000_slice00_valid :
    ((phiSecondCornerRowsChunk000.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk000_slice01_valid :
    ((phiSecondCornerRowsChunk000.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk000_slice02_valid :
    ((phiSecondCornerRowsChunk000.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk000_slice03_valid :
    ((phiSecondCornerRowsChunk000.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk000_slice04_valid :
    ((phiSecondCornerRowsChunk000.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk000_slice05_valid :
    ((phiSecondCornerRowsChunk000.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk000_slice06_valid :
    ((phiSecondCornerRowsChunk000.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk000_slice07_valid :
    ((phiSecondCornerRowsChunk000.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk000_tail_valid :
    (phiSecondCornerRowsChunk000.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk000_all_valid : phiSecondCornerRowsChunk000.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk000 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk000_slice00_valid
    · exact phiSecond_chunk000_slice01_valid
    · exact phiSecond_chunk000_slice02_valid
    · exact phiSecond_chunk000_slice03_valid
    · exact phiSecond_chunk000_slice04_valid
    · exact phiSecond_chunk000_slice05_valid
    · exact phiSecond_chunk000_slice06_valid
    · exact phiSecond_chunk000_slice07_valid
  · exact phiSecond_chunk000_tail_valid

theorem phiSecond_chunk001_slice00_valid :
    ((phiSecondCornerRowsChunk001.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk001_slice01_valid :
    ((phiSecondCornerRowsChunk001.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk001_slice02_valid :
    ((phiSecondCornerRowsChunk001.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk001_slice03_valid :
    ((phiSecondCornerRowsChunk001.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk001_slice04_valid :
    ((phiSecondCornerRowsChunk001.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk001_slice05_valid :
    ((phiSecondCornerRowsChunk001.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk001_slice06_valid :
    ((phiSecondCornerRowsChunk001.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk001_slice07_valid :
    ((phiSecondCornerRowsChunk001.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk001_tail_valid :
    (phiSecondCornerRowsChunk001.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk001_all_valid : phiSecondCornerRowsChunk001.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk001 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk001_slice00_valid
    · exact phiSecond_chunk001_slice01_valid
    · exact phiSecond_chunk001_slice02_valid
    · exact phiSecond_chunk001_slice03_valid
    · exact phiSecond_chunk001_slice04_valid
    · exact phiSecond_chunk001_slice05_valid
    · exact phiSecond_chunk001_slice06_valid
    · exact phiSecond_chunk001_slice07_valid
  · exact phiSecond_chunk001_tail_valid

theorem phiSecond_chunk002_slice00_valid :
    ((phiSecondCornerRowsChunk002.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk002_slice01_valid :
    ((phiSecondCornerRowsChunk002.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk002_slice02_valid :
    ((phiSecondCornerRowsChunk002.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk002_slice03_valid :
    ((phiSecondCornerRowsChunk002.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk002_slice04_valid :
    ((phiSecondCornerRowsChunk002.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk002_slice05_valid :
    ((phiSecondCornerRowsChunk002.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk002_slice06_valid :
    ((phiSecondCornerRowsChunk002.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk002_slice07_valid :
    ((phiSecondCornerRowsChunk002.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk002_tail_valid :
    (phiSecondCornerRowsChunk002.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk002_all_valid : phiSecondCornerRowsChunk002.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk002 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk002_slice00_valid
    · exact phiSecond_chunk002_slice01_valid
    · exact phiSecond_chunk002_slice02_valid
    · exact phiSecond_chunk002_slice03_valid
    · exact phiSecond_chunk002_slice04_valid
    · exact phiSecond_chunk002_slice05_valid
    · exact phiSecond_chunk002_slice06_valid
    · exact phiSecond_chunk002_slice07_valid
  · exact phiSecond_chunk002_tail_valid

theorem phiSecond_chunk003_slice00_valid :
    ((phiSecondCornerRowsChunk003.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk003_slice01_valid :
    ((phiSecondCornerRowsChunk003.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk003_slice02_valid :
    ((phiSecondCornerRowsChunk003.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk003_slice03_valid :
    ((phiSecondCornerRowsChunk003.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk003_slice04_valid :
    ((phiSecondCornerRowsChunk003.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk003_slice05_valid :
    ((phiSecondCornerRowsChunk003.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk003_slice06_valid :
    ((phiSecondCornerRowsChunk003.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk003_slice07_valid :
    ((phiSecondCornerRowsChunk003.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk003_tail_valid :
    (phiSecondCornerRowsChunk003.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk003_all_valid : phiSecondCornerRowsChunk003.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk003 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk003_slice00_valid
    · exact phiSecond_chunk003_slice01_valid
    · exact phiSecond_chunk003_slice02_valid
    · exact phiSecond_chunk003_slice03_valid
    · exact phiSecond_chunk003_slice04_valid
    · exact phiSecond_chunk003_slice05_valid
    · exact phiSecond_chunk003_slice06_valid
    · exact phiSecond_chunk003_slice07_valid
  · exact phiSecond_chunk003_tail_valid

theorem phiSecond_chunk004_slice00_valid :
    ((phiSecondCornerRowsChunk004.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk004_slice01_valid :
    ((phiSecondCornerRowsChunk004.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk004_slice02_valid :
    ((phiSecondCornerRowsChunk004.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk004_slice03_valid :
    ((phiSecondCornerRowsChunk004.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk004_slice04_valid :
    ((phiSecondCornerRowsChunk004.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk004_slice05_valid :
    ((phiSecondCornerRowsChunk004.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk004_slice06_valid :
    ((phiSecondCornerRowsChunk004.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk004_slice07_valid :
    ((phiSecondCornerRowsChunk004.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk004_tail_valid :
    (phiSecondCornerRowsChunk004.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk004_all_valid : phiSecondCornerRowsChunk004.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk004 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk004_slice00_valid
    · exact phiSecond_chunk004_slice01_valid
    · exact phiSecond_chunk004_slice02_valid
    · exact phiSecond_chunk004_slice03_valid
    · exact phiSecond_chunk004_slice04_valid
    · exact phiSecond_chunk004_slice05_valid
    · exact phiSecond_chunk004_slice06_valid
    · exact phiSecond_chunk004_slice07_valid
  · exact phiSecond_chunk004_tail_valid

theorem phiSecond_chunk005_slice00_valid :
    ((phiSecondCornerRowsChunk005.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk005_slice01_valid :
    ((phiSecondCornerRowsChunk005.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk005_slice02_valid :
    ((phiSecondCornerRowsChunk005.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk005_slice03_valid :
    ((phiSecondCornerRowsChunk005.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk005_slice04_valid :
    ((phiSecondCornerRowsChunk005.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk005_slice05_valid :
    ((phiSecondCornerRowsChunk005.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk005_slice06_valid :
    ((phiSecondCornerRowsChunk005.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk005_slice07_valid :
    ((phiSecondCornerRowsChunk005.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk005_tail_valid :
    (phiSecondCornerRowsChunk005.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk005_all_valid : phiSecondCornerRowsChunk005.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk005 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk005_slice00_valid
    · exact phiSecond_chunk005_slice01_valid
    · exact phiSecond_chunk005_slice02_valid
    · exact phiSecond_chunk005_slice03_valid
    · exact phiSecond_chunk005_slice04_valid
    · exact phiSecond_chunk005_slice05_valid
    · exact phiSecond_chunk005_slice06_valid
    · exact phiSecond_chunk005_slice07_valid
  · exact phiSecond_chunk005_tail_valid

theorem phiSecond_chunk006_slice00_valid :
    ((phiSecondCornerRowsChunk006.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk006_slice01_valid :
    ((phiSecondCornerRowsChunk006.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk006_slice02_valid :
    ((phiSecondCornerRowsChunk006.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk006_slice03_valid :
    ((phiSecondCornerRowsChunk006.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk006_slice04_valid :
    ((phiSecondCornerRowsChunk006.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk006_slice05_valid :
    ((phiSecondCornerRowsChunk006.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk006_slice06_valid :
    ((phiSecondCornerRowsChunk006.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk006_slice07_valid :
    ((phiSecondCornerRowsChunk006.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk006_tail_valid :
    (phiSecondCornerRowsChunk006.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk006_all_valid : phiSecondCornerRowsChunk006.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk006 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk006_slice00_valid
    · exact phiSecond_chunk006_slice01_valid
    · exact phiSecond_chunk006_slice02_valid
    · exact phiSecond_chunk006_slice03_valid
    · exact phiSecond_chunk006_slice04_valid
    · exact phiSecond_chunk006_slice05_valid
    · exact phiSecond_chunk006_slice06_valid
    · exact phiSecond_chunk006_slice07_valid
  · exact phiSecond_chunk006_tail_valid

theorem phiSecond_chunk007_slice00_valid :
    ((phiSecondCornerRowsChunk007.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk007_slice01_valid :
    ((phiSecondCornerRowsChunk007.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk007_slice02_valid :
    ((phiSecondCornerRowsChunk007.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk007_slice03_valid :
    ((phiSecondCornerRowsChunk007.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk007_slice04_valid :
    ((phiSecondCornerRowsChunk007.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk007_slice05_valid :
    ((phiSecondCornerRowsChunk007.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk007_slice06_valid :
    ((phiSecondCornerRowsChunk007.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk007_slice07_valid :
    ((phiSecondCornerRowsChunk007.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk007_tail_valid :
    (phiSecondCornerRowsChunk007.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk007_all_valid : phiSecondCornerRowsChunk007.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk007 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk007_slice00_valid
    · exact phiSecond_chunk007_slice01_valid
    · exact phiSecond_chunk007_slice02_valid
    · exact phiSecond_chunk007_slice03_valid
    · exact phiSecond_chunk007_slice04_valid
    · exact phiSecond_chunk007_slice05_valid
    · exact phiSecond_chunk007_slice06_valid
    · exact phiSecond_chunk007_slice07_valid
  · exact phiSecond_chunk007_tail_valid

theorem phiSecond_chunk008_slice00_valid :
    ((phiSecondCornerRowsChunk008.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk008_slice01_valid :
    ((phiSecondCornerRowsChunk008.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk008_slice02_valid :
    ((phiSecondCornerRowsChunk008.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk008_slice03_valid :
    ((phiSecondCornerRowsChunk008.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk008_slice04_valid :
    ((phiSecondCornerRowsChunk008.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk008_slice05_valid :
    ((phiSecondCornerRowsChunk008.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk008_slice06_valid :
    ((phiSecondCornerRowsChunk008.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk008_slice07_valid :
    ((phiSecondCornerRowsChunk008.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk008_tail_valid :
    (phiSecondCornerRowsChunk008.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk008_all_valid : phiSecondCornerRowsChunk008.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk008 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk008_slice00_valid
    · exact phiSecond_chunk008_slice01_valid
    · exact phiSecond_chunk008_slice02_valid
    · exact phiSecond_chunk008_slice03_valid
    · exact phiSecond_chunk008_slice04_valid
    · exact phiSecond_chunk008_slice05_valid
    · exact phiSecond_chunk008_slice06_valid
    · exact phiSecond_chunk008_slice07_valid
  · exact phiSecond_chunk008_tail_valid

theorem phiSecond_chunk009_slice00_valid :
    ((phiSecondCornerRowsChunk009.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk009_slice01_valid :
    ((phiSecondCornerRowsChunk009.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk009_slice02_valid :
    ((phiSecondCornerRowsChunk009.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk009_slice03_valid :
    ((phiSecondCornerRowsChunk009.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk009_slice04_valid :
    ((phiSecondCornerRowsChunk009.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk009_slice05_valid :
    ((phiSecondCornerRowsChunk009.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk009_slice06_valid :
    ((phiSecondCornerRowsChunk009.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk009_slice07_valid :
    ((phiSecondCornerRowsChunk009.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk009_tail_valid :
    (phiSecondCornerRowsChunk009.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk009_all_valid : phiSecondCornerRowsChunk009.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk009 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk009_slice00_valid
    · exact phiSecond_chunk009_slice01_valid
    · exact phiSecond_chunk009_slice02_valid
    · exact phiSecond_chunk009_slice03_valid
    · exact phiSecond_chunk009_slice04_valid
    · exact phiSecond_chunk009_slice05_valid
    · exact phiSecond_chunk009_slice06_valid
    · exact phiSecond_chunk009_slice07_valid
  · exact phiSecond_chunk009_tail_valid

theorem phiSecond_chunk010_slice00_valid :
    ((phiSecondCornerRowsChunk010.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk010_slice01_valid :
    ((phiSecondCornerRowsChunk010.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk010_slice02_valid :
    ((phiSecondCornerRowsChunk010.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk010_slice03_valid :
    ((phiSecondCornerRowsChunk010.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk010_slice04_valid :
    ((phiSecondCornerRowsChunk010.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk010_slice05_valid :
    ((phiSecondCornerRowsChunk010.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk010_slice06_valid :
    ((phiSecondCornerRowsChunk010.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk010_slice07_valid :
    ((phiSecondCornerRowsChunk010.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk010_tail_valid :
    (phiSecondCornerRowsChunk010.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk010_all_valid : phiSecondCornerRowsChunk010.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk010 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk010_slice00_valid
    · exact phiSecond_chunk010_slice01_valid
    · exact phiSecond_chunk010_slice02_valid
    · exact phiSecond_chunk010_slice03_valid
    · exact phiSecond_chunk010_slice04_valid
    · exact phiSecond_chunk010_slice05_valid
    · exact phiSecond_chunk010_slice06_valid
    · exact phiSecond_chunk010_slice07_valid
  · exact phiSecond_chunk010_tail_valid

theorem phiSecond_chunk011_slice00_valid :
    ((phiSecondCornerRowsChunk011.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk011_slice01_valid :
    ((phiSecondCornerRowsChunk011.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk011_slice02_valid :
    ((phiSecondCornerRowsChunk011.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk011_slice03_valid :
    ((phiSecondCornerRowsChunk011.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk011_slice04_valid :
    ((phiSecondCornerRowsChunk011.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk011_slice05_valid :
    ((phiSecondCornerRowsChunk011.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk011_slice06_valid :
    ((phiSecondCornerRowsChunk011.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk011_slice07_valid :
    ((phiSecondCornerRowsChunk011.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk011_tail_valid :
    (phiSecondCornerRowsChunk011.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk011_all_valid : phiSecondCornerRowsChunk011.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk011 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk011_slice00_valid
    · exact phiSecond_chunk011_slice01_valid
    · exact phiSecond_chunk011_slice02_valid
    · exact phiSecond_chunk011_slice03_valid
    · exact phiSecond_chunk011_slice04_valid
    · exact phiSecond_chunk011_slice05_valid
    · exact phiSecond_chunk011_slice06_valid
    · exact phiSecond_chunk011_slice07_valid
  · exact phiSecond_chunk011_tail_valid

theorem phiSecond_chunk012_slice00_valid :
    ((phiSecondCornerRowsChunk012.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk012_slice01_valid :
    ((phiSecondCornerRowsChunk012.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk012_slice02_valid :
    ((phiSecondCornerRowsChunk012.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk012_slice03_valid :
    ((phiSecondCornerRowsChunk012.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk012_slice04_valid :
    ((phiSecondCornerRowsChunk012.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk012_slice05_valid :
    ((phiSecondCornerRowsChunk012.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk012_slice06_valid :
    ((phiSecondCornerRowsChunk012.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk012_slice07_valid :
    ((phiSecondCornerRowsChunk012.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk012_tail_valid :
    (phiSecondCornerRowsChunk012.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk012_all_valid : phiSecondCornerRowsChunk012.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk012 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk012_slice00_valid
    · exact phiSecond_chunk012_slice01_valid
    · exact phiSecond_chunk012_slice02_valid
    · exact phiSecond_chunk012_slice03_valid
    · exact phiSecond_chunk012_slice04_valid
    · exact phiSecond_chunk012_slice05_valid
    · exact phiSecond_chunk012_slice06_valid
    · exact phiSecond_chunk012_slice07_valid
  · exact phiSecond_chunk012_tail_valid

theorem phiSecond_chunk013_slice00_valid :
    ((phiSecondCornerRowsChunk013.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk013_slice01_valid :
    ((phiSecondCornerRowsChunk013.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk013_slice02_valid :
    ((phiSecondCornerRowsChunk013.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk013_slice03_valid :
    ((phiSecondCornerRowsChunk013.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk013_slice04_valid :
    ((phiSecondCornerRowsChunk013.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk013_slice05_valid :
    ((phiSecondCornerRowsChunk013.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk013_slice06_valid :
    ((phiSecondCornerRowsChunk013.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk013_slice07_valid :
    ((phiSecondCornerRowsChunk013.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk013_tail_valid :
    (phiSecondCornerRowsChunk013.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk013_all_valid : phiSecondCornerRowsChunk013.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk013 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk013_slice00_valid
    · exact phiSecond_chunk013_slice01_valid
    · exact phiSecond_chunk013_slice02_valid
    · exact phiSecond_chunk013_slice03_valid
    · exact phiSecond_chunk013_slice04_valid
    · exact phiSecond_chunk013_slice05_valid
    · exact phiSecond_chunk013_slice06_valid
    · exact phiSecond_chunk013_slice07_valid
  · exact phiSecond_chunk013_tail_valid

theorem phiSecond_chunk014_slice00_valid :
    ((phiSecondCornerRowsChunk014.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk014_slice01_valid :
    ((phiSecondCornerRowsChunk014.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk014_slice02_valid :
    ((phiSecondCornerRowsChunk014.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk014_slice03_valid :
    ((phiSecondCornerRowsChunk014.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk014_slice04_valid :
    ((phiSecondCornerRowsChunk014.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk014_slice05_valid :
    ((phiSecondCornerRowsChunk014.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk014_slice06_valid :
    ((phiSecondCornerRowsChunk014.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk014_slice07_valid :
    ((phiSecondCornerRowsChunk014.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk014_tail_valid :
    (phiSecondCornerRowsChunk014.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk014_all_valid : phiSecondCornerRowsChunk014.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk014 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk014_slice00_valid
    · exact phiSecond_chunk014_slice01_valid
    · exact phiSecond_chunk014_slice02_valid
    · exact phiSecond_chunk014_slice03_valid
    · exact phiSecond_chunk014_slice04_valid
    · exact phiSecond_chunk014_slice05_valid
    · exact phiSecond_chunk014_slice06_valid
    · exact phiSecond_chunk014_slice07_valid
  · exact phiSecond_chunk014_tail_valid

theorem phiSecond_chunk015_slice00_valid :
    ((phiSecondCornerRowsChunk015.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk015_slice01_valid :
    ((phiSecondCornerRowsChunk015.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk015_slice02_valid :
    ((phiSecondCornerRowsChunk015.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk015_slice03_valid :
    ((phiSecondCornerRowsChunk015.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk015_slice04_valid :
    ((phiSecondCornerRowsChunk015.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk015_slice05_valid :
    ((phiSecondCornerRowsChunk015.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk015_slice06_valid :
    ((phiSecondCornerRowsChunk015.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk015_slice07_valid :
    ((phiSecondCornerRowsChunk015.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk015_tail_valid :
    (phiSecondCornerRowsChunk015.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk015_all_valid : phiSecondCornerRowsChunk015.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk015 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk015_slice00_valid
    · exact phiSecond_chunk015_slice01_valid
    · exact phiSecond_chunk015_slice02_valid
    · exact phiSecond_chunk015_slice03_valid
    · exact phiSecond_chunk015_slice04_valid
    · exact phiSecond_chunk015_slice05_valid
    · exact phiSecond_chunk015_slice06_valid
    · exact phiSecond_chunk015_slice07_valid
  · exact phiSecond_chunk015_tail_valid

theorem phiSecond_chunk016_slice00_valid :
    ((phiSecondCornerRowsChunk016.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk016_slice01_valid :
    ((phiSecondCornerRowsChunk016.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk016_slice02_valid :
    ((phiSecondCornerRowsChunk016.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk016_slice03_valid :
    ((phiSecondCornerRowsChunk016.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk016_slice04_valid :
    ((phiSecondCornerRowsChunk016.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk016_slice05_valid :
    ((phiSecondCornerRowsChunk016.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk016_slice06_valid :
    ((phiSecondCornerRowsChunk016.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk016_slice07_valid :
    ((phiSecondCornerRowsChunk016.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk016_tail_valid :
    (phiSecondCornerRowsChunk016.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk016_all_valid : phiSecondCornerRowsChunk016.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk016 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk016_slice00_valid
    · exact phiSecond_chunk016_slice01_valid
    · exact phiSecond_chunk016_slice02_valid
    · exact phiSecond_chunk016_slice03_valid
    · exact phiSecond_chunk016_slice04_valid
    · exact phiSecond_chunk016_slice05_valid
    · exact phiSecond_chunk016_slice06_valid
    · exact phiSecond_chunk016_slice07_valid
  · exact phiSecond_chunk016_tail_valid

theorem phiSecond_chunk017_slice00_valid :
    ((phiSecondCornerRowsChunk017.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk017_slice01_valid :
    ((phiSecondCornerRowsChunk017.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk017_slice02_valid :
    ((phiSecondCornerRowsChunk017.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk017_slice03_valid :
    ((phiSecondCornerRowsChunk017.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk017_slice04_valid :
    ((phiSecondCornerRowsChunk017.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk017_slice05_valid :
    ((phiSecondCornerRowsChunk017.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk017_slice06_valid :
    ((phiSecondCornerRowsChunk017.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk017_slice07_valid :
    ((phiSecondCornerRowsChunk017.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk017_tail_valid :
    (phiSecondCornerRowsChunk017.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk017_all_valid : phiSecondCornerRowsChunk017.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk017 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk017_slice00_valid
    · exact phiSecond_chunk017_slice01_valid
    · exact phiSecond_chunk017_slice02_valid
    · exact phiSecond_chunk017_slice03_valid
    · exact phiSecond_chunk017_slice04_valid
    · exact phiSecond_chunk017_slice05_valid
    · exact phiSecond_chunk017_slice06_valid
    · exact phiSecond_chunk017_slice07_valid
  · exact phiSecond_chunk017_tail_valid

theorem phiSecond_chunk018_slice00_valid :
    ((phiSecondCornerRowsChunk018.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk018_slice01_valid :
    ((phiSecondCornerRowsChunk018.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk018_slice02_valid :
    ((phiSecondCornerRowsChunk018.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk018_slice03_valid :
    ((phiSecondCornerRowsChunk018.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk018_slice04_valid :
    ((phiSecondCornerRowsChunk018.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk018_slice05_valid :
    ((phiSecondCornerRowsChunk018.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk018_slice06_valid :
    ((phiSecondCornerRowsChunk018.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk018_slice07_valid :
    ((phiSecondCornerRowsChunk018.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk018_tail_valid :
    (phiSecondCornerRowsChunk018.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk018_all_valid : phiSecondCornerRowsChunk018.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk018 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk018_slice00_valid
    · exact phiSecond_chunk018_slice01_valid
    · exact phiSecond_chunk018_slice02_valid
    · exact phiSecond_chunk018_slice03_valid
    · exact phiSecond_chunk018_slice04_valid
    · exact phiSecond_chunk018_slice05_valid
    · exact phiSecond_chunk018_slice06_valid
    · exact phiSecond_chunk018_slice07_valid
  · exact phiSecond_chunk018_tail_valid

theorem phiSecond_chunk019_slice00_valid :
    ((phiSecondCornerRowsChunk019.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk019_slice01_valid :
    ((phiSecondCornerRowsChunk019.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk019_slice02_valid :
    ((phiSecondCornerRowsChunk019.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk019_slice03_valid :
    ((phiSecondCornerRowsChunk019.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk019_slice04_valid :
    ((phiSecondCornerRowsChunk019.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk019_slice05_valid :
    ((phiSecondCornerRowsChunk019.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk019_slice06_valid :
    ((phiSecondCornerRowsChunk019.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk019_slice07_valid :
    ((phiSecondCornerRowsChunk019.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk019_tail_valid :
    (phiSecondCornerRowsChunk019.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk019_all_valid : phiSecondCornerRowsChunk019.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk019 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk019_slice00_valid
    · exact phiSecond_chunk019_slice01_valid
    · exact phiSecond_chunk019_slice02_valid
    · exact phiSecond_chunk019_slice03_valid
    · exact phiSecond_chunk019_slice04_valid
    · exact phiSecond_chunk019_slice05_valid
    · exact phiSecond_chunk019_slice06_valid
    · exact phiSecond_chunk019_slice07_valid
  · exact phiSecond_chunk019_tail_valid

theorem phiSecond_chunk020_slice00_valid :
    ((phiSecondCornerRowsChunk020.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk020_slice01_valid :
    ((phiSecondCornerRowsChunk020.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk020_slice02_valid :
    ((phiSecondCornerRowsChunk020.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk020_slice03_valid :
    ((phiSecondCornerRowsChunk020.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk020_slice04_valid :
    ((phiSecondCornerRowsChunk020.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk020_slice05_valid :
    ((phiSecondCornerRowsChunk020.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk020_slice06_valid :
    ((phiSecondCornerRowsChunk020.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk020_slice07_valid :
    ((phiSecondCornerRowsChunk020.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk020_tail_valid :
    (phiSecondCornerRowsChunk020.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk020_all_valid : phiSecondCornerRowsChunk020.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk020 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk020_slice00_valid
    · exact phiSecond_chunk020_slice01_valid
    · exact phiSecond_chunk020_slice02_valid
    · exact phiSecond_chunk020_slice03_valid
    · exact phiSecond_chunk020_slice04_valid
    · exact phiSecond_chunk020_slice05_valid
    · exact phiSecond_chunk020_slice06_valid
    · exact phiSecond_chunk020_slice07_valid
  · exact phiSecond_chunk020_tail_valid

theorem phiSecond_chunk021_slice00_valid :
    ((phiSecondCornerRowsChunk021.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk021_slice01_valid :
    ((phiSecondCornerRowsChunk021.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk021_slice02_valid :
    ((phiSecondCornerRowsChunk021.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk021_slice03_valid :
    ((phiSecondCornerRowsChunk021.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk021_slice04_valid :
    ((phiSecondCornerRowsChunk021.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk021_slice05_valid :
    ((phiSecondCornerRowsChunk021.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk021_slice06_valid :
    ((phiSecondCornerRowsChunk021.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk021_slice07_valid :
    ((phiSecondCornerRowsChunk021.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk021_tail_valid :
    (phiSecondCornerRowsChunk021.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk021_all_valid : phiSecondCornerRowsChunk021.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk021 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk021_slice00_valid
    · exact phiSecond_chunk021_slice01_valid
    · exact phiSecond_chunk021_slice02_valid
    · exact phiSecond_chunk021_slice03_valid
    · exact phiSecond_chunk021_slice04_valid
    · exact phiSecond_chunk021_slice05_valid
    · exact phiSecond_chunk021_slice06_valid
    · exact phiSecond_chunk021_slice07_valid
  · exact phiSecond_chunk021_tail_valid

theorem phiSecond_chunk022_slice00_valid :
    ((phiSecondCornerRowsChunk022.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk022_slice01_valid :
    ((phiSecondCornerRowsChunk022.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk022_slice02_valid :
    ((phiSecondCornerRowsChunk022.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk022_slice03_valid :
    ((phiSecondCornerRowsChunk022.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk022_slice04_valid :
    ((phiSecondCornerRowsChunk022.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk022_slice05_valid :
    ((phiSecondCornerRowsChunk022.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk022_slice06_valid :
    ((phiSecondCornerRowsChunk022.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk022_slice07_valid :
    ((phiSecondCornerRowsChunk022.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk022_tail_valid :
    (phiSecondCornerRowsChunk022.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk022_all_valid : phiSecondCornerRowsChunk022.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk022 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk022_slice00_valid
    · exact phiSecond_chunk022_slice01_valid
    · exact phiSecond_chunk022_slice02_valid
    · exact phiSecond_chunk022_slice03_valid
    · exact phiSecond_chunk022_slice04_valid
    · exact phiSecond_chunk022_slice05_valid
    · exact phiSecond_chunk022_slice06_valid
    · exact phiSecond_chunk022_slice07_valid
  · exact phiSecond_chunk022_tail_valid

theorem phiSecond_chunk023_slice00_valid :
    ((phiSecondCornerRowsChunk023.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk023_slice01_valid :
    ((phiSecondCornerRowsChunk023.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk023_slice02_valid :
    ((phiSecondCornerRowsChunk023.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk023_slice03_valid :
    ((phiSecondCornerRowsChunk023.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk023_slice04_valid :
    ((phiSecondCornerRowsChunk023.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk023_slice05_valid :
    ((phiSecondCornerRowsChunk023.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk023_slice06_valid :
    ((phiSecondCornerRowsChunk023.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk023_slice07_valid :
    ((phiSecondCornerRowsChunk023.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk023_tail_valid :
    (phiSecondCornerRowsChunk023.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk023_all_valid : phiSecondCornerRowsChunk023.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk023 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk023_slice00_valid
    · exact phiSecond_chunk023_slice01_valid
    · exact phiSecond_chunk023_slice02_valid
    · exact phiSecond_chunk023_slice03_valid
    · exact phiSecond_chunk023_slice04_valid
    · exact phiSecond_chunk023_slice05_valid
    · exact phiSecond_chunk023_slice06_valid
    · exact phiSecond_chunk023_slice07_valid
  · exact phiSecond_chunk023_tail_valid

theorem phiSecond_chunk024_slice00_valid :
    ((phiSecondCornerRowsChunk024.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk024_slice01_valid :
    ((phiSecondCornerRowsChunk024.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk024_slice02_valid :
    ((phiSecondCornerRowsChunk024.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk024_slice03_valid :
    ((phiSecondCornerRowsChunk024.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk024_slice04_valid :
    ((phiSecondCornerRowsChunk024.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk024_slice05_valid :
    ((phiSecondCornerRowsChunk024.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk024_slice06_valid :
    ((phiSecondCornerRowsChunk024.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk024_slice07_valid :
    ((phiSecondCornerRowsChunk024.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk024_tail_valid :
    (phiSecondCornerRowsChunk024.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk024_all_valid : phiSecondCornerRowsChunk024.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk024 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk024_slice00_valid
    · exact phiSecond_chunk024_slice01_valid
    · exact phiSecond_chunk024_slice02_valid
    · exact phiSecond_chunk024_slice03_valid
    · exact phiSecond_chunk024_slice04_valid
    · exact phiSecond_chunk024_slice05_valid
    · exact phiSecond_chunk024_slice06_valid
    · exact phiSecond_chunk024_slice07_valid
  · exact phiSecond_chunk024_tail_valid

theorem phiSecond_chunk025_slice00_valid :
    ((phiSecondCornerRowsChunk025.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk025_slice01_valid :
    ((phiSecondCornerRowsChunk025.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk025_slice02_valid :
    ((phiSecondCornerRowsChunk025.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk025_slice03_valid :
    ((phiSecondCornerRowsChunk025.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk025_slice04_valid :
    ((phiSecondCornerRowsChunk025.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk025_slice05_valid :
    ((phiSecondCornerRowsChunk025.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk025_slice06_valid :
    ((phiSecondCornerRowsChunk025.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk025_slice07_valid :
    ((phiSecondCornerRowsChunk025.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk025_tail_valid :
    (phiSecondCornerRowsChunk025.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk025_all_valid : phiSecondCornerRowsChunk025.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk025 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk025_slice00_valid
    · exact phiSecond_chunk025_slice01_valid
    · exact phiSecond_chunk025_slice02_valid
    · exact phiSecond_chunk025_slice03_valid
    · exact phiSecond_chunk025_slice04_valid
    · exact phiSecond_chunk025_slice05_valid
    · exact phiSecond_chunk025_slice06_valid
    · exact phiSecond_chunk025_slice07_valid
  · exact phiSecond_chunk025_tail_valid

theorem phiSecond_chunk026_slice00_valid :
    ((phiSecondCornerRowsChunk026.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk026_slice01_valid :
    ((phiSecondCornerRowsChunk026.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk026_slice02_valid :
    ((phiSecondCornerRowsChunk026.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk026_slice03_valid :
    ((phiSecondCornerRowsChunk026.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk026_slice04_valid :
    ((phiSecondCornerRowsChunk026.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk026_slice05_valid :
    ((phiSecondCornerRowsChunk026.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk026_slice06_valid :
    ((phiSecondCornerRowsChunk026.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk026_slice07_valid :
    ((phiSecondCornerRowsChunk026.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk026_tail_valid :
    (phiSecondCornerRowsChunk026.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk026_all_valid : phiSecondCornerRowsChunk026.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk026 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk026_slice00_valid
    · exact phiSecond_chunk026_slice01_valid
    · exact phiSecond_chunk026_slice02_valid
    · exact phiSecond_chunk026_slice03_valid
    · exact phiSecond_chunk026_slice04_valid
    · exact phiSecond_chunk026_slice05_valid
    · exact phiSecond_chunk026_slice06_valid
    · exact phiSecond_chunk026_slice07_valid
  · exact phiSecond_chunk026_tail_valid

theorem phiSecond_chunk027_slice00_valid :
    ((phiSecondCornerRowsChunk027.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk027_slice01_valid :
    ((phiSecondCornerRowsChunk027.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk027_slice02_valid :
    ((phiSecondCornerRowsChunk027.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk027_slice03_valid :
    ((phiSecondCornerRowsChunk027.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk027_slice04_valid :
    ((phiSecondCornerRowsChunk027.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk027_slice05_valid :
    ((phiSecondCornerRowsChunk027.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk027_slice06_valid :
    ((phiSecondCornerRowsChunk027.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk027_slice07_valid :
    ((phiSecondCornerRowsChunk027.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk027_tail_valid :
    (phiSecondCornerRowsChunk027.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk027_all_valid : phiSecondCornerRowsChunk027.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk027 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk027_slice00_valid
    · exact phiSecond_chunk027_slice01_valid
    · exact phiSecond_chunk027_slice02_valid
    · exact phiSecond_chunk027_slice03_valid
    · exact phiSecond_chunk027_slice04_valid
    · exact phiSecond_chunk027_slice05_valid
    · exact phiSecond_chunk027_slice06_valid
    · exact phiSecond_chunk027_slice07_valid
  · exact phiSecond_chunk027_tail_valid

theorem phiSecond_chunk028_slice00_valid :
    ((phiSecondCornerRowsChunk028.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk028_slice01_valid :
    ((phiSecondCornerRowsChunk028.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk028_slice02_valid :
    ((phiSecondCornerRowsChunk028.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk028_slice03_valid :
    ((phiSecondCornerRowsChunk028.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk028_slice04_valid :
    ((phiSecondCornerRowsChunk028.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk028_slice05_valid :
    ((phiSecondCornerRowsChunk028.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk028_slice06_valid :
    ((phiSecondCornerRowsChunk028.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk028_slice07_valid :
    ((phiSecondCornerRowsChunk028.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk028_tail_valid :
    (phiSecondCornerRowsChunk028.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk028_all_valid : phiSecondCornerRowsChunk028.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk028 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk028_slice00_valid
    · exact phiSecond_chunk028_slice01_valid
    · exact phiSecond_chunk028_slice02_valid
    · exact phiSecond_chunk028_slice03_valid
    · exact phiSecond_chunk028_slice04_valid
    · exact phiSecond_chunk028_slice05_valid
    · exact phiSecond_chunk028_slice06_valid
    · exact phiSecond_chunk028_slice07_valid
  · exact phiSecond_chunk028_tail_valid

theorem phiSecond_chunk029_slice00_valid :
    ((phiSecondCornerRowsChunk029.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk029_slice01_valid :
    ((phiSecondCornerRowsChunk029.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk029_slice02_valid :
    ((phiSecondCornerRowsChunk029.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk029_slice03_valid :
    ((phiSecondCornerRowsChunk029.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk029_slice04_valid :
    ((phiSecondCornerRowsChunk029.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk029_slice05_valid :
    ((phiSecondCornerRowsChunk029.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk029_slice06_valid :
    ((phiSecondCornerRowsChunk029.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk029_slice07_valid :
    ((phiSecondCornerRowsChunk029.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk029_tail_valid :
    (phiSecondCornerRowsChunk029.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk029_all_valid : phiSecondCornerRowsChunk029.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk029 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk029_slice00_valid
    · exact phiSecond_chunk029_slice01_valid
    · exact phiSecond_chunk029_slice02_valid
    · exact phiSecond_chunk029_slice03_valid
    · exact phiSecond_chunk029_slice04_valid
    · exact phiSecond_chunk029_slice05_valid
    · exact phiSecond_chunk029_slice06_valid
    · exact phiSecond_chunk029_slice07_valid
  · exact phiSecond_chunk029_tail_valid

theorem phiSecond_chunk030_slice00_valid :
    ((phiSecondCornerRowsChunk030.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk030_slice01_valid :
    ((phiSecondCornerRowsChunk030.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk030_slice02_valid :
    ((phiSecondCornerRowsChunk030.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk030_slice03_valid :
    ((phiSecondCornerRowsChunk030.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk030_slice04_valid :
    ((phiSecondCornerRowsChunk030.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk030_slice05_valid :
    ((phiSecondCornerRowsChunk030.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk030_slice06_valid :
    ((phiSecondCornerRowsChunk030.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk030_slice07_valid :
    ((phiSecondCornerRowsChunk030.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk030_tail_valid :
    (phiSecondCornerRowsChunk030.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk030_all_valid : phiSecondCornerRowsChunk030.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk030 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk030_slice00_valid
    · exact phiSecond_chunk030_slice01_valid
    · exact phiSecond_chunk030_slice02_valid
    · exact phiSecond_chunk030_slice03_valid
    · exact phiSecond_chunk030_slice04_valid
    · exact phiSecond_chunk030_slice05_valid
    · exact phiSecond_chunk030_slice06_valid
    · exact phiSecond_chunk030_slice07_valid
  · exact phiSecond_chunk030_tail_valid

theorem phiSecond_chunk031_slice00_valid :
    ((phiSecondCornerRowsChunk031.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk031_slice01_valid :
    ((phiSecondCornerRowsChunk031.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk031_slice02_valid :
    ((phiSecondCornerRowsChunk031.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk031_slice03_valid :
    ((phiSecondCornerRowsChunk031.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk031_slice04_valid :
    ((phiSecondCornerRowsChunk031.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk031_slice05_valid :
    ((phiSecondCornerRowsChunk031.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk031_slice06_valid :
    ((phiSecondCornerRowsChunk031.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk031_slice07_valid :
    ((phiSecondCornerRowsChunk031.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk031_tail_valid :
    (phiSecondCornerRowsChunk031.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk031_all_valid : phiSecondCornerRowsChunk031.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk031 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk031_slice00_valid
    · exact phiSecond_chunk031_slice01_valid
    · exact phiSecond_chunk031_slice02_valid
    · exact phiSecond_chunk031_slice03_valid
    · exact phiSecond_chunk031_slice04_valid
    · exact phiSecond_chunk031_slice05_valid
    · exact phiSecond_chunk031_slice06_valid
    · exact phiSecond_chunk031_slice07_valid
  · exact phiSecond_chunk031_tail_valid

theorem phiSecond_chunk032_slice00_valid :
    ((phiSecondCornerRowsChunk032.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk032_slice01_valid :
    ((phiSecondCornerRowsChunk032.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk032_slice02_valid :
    ((phiSecondCornerRowsChunk032.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk032_slice03_valid :
    ((phiSecondCornerRowsChunk032.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk032_slice04_valid :
    ((phiSecondCornerRowsChunk032.drop (64 * 4)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk032_slice05_valid :
    ((phiSecondCornerRowsChunk032.drop (64 * 5)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk032_slice06_valid :
    ((phiSecondCornerRowsChunk032.drop (64 * 6)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk032_slice07_valid :
    ((phiSecondCornerRowsChunk032.drop (64 * 7)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk032_tail_valid :
    (phiSecondCornerRowsChunk032.drop (64 * 8)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk032_all_valid : phiSecondCornerRowsChunk032.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk032 8
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk032_slice00_valid
    · exact phiSecond_chunk032_slice01_valid
    · exact phiSecond_chunk032_slice02_valid
    · exact phiSecond_chunk032_slice03_valid
    · exact phiSecond_chunk032_slice04_valid
    · exact phiSecond_chunk032_slice05_valid
    · exact phiSecond_chunk032_slice06_valid
    · exact phiSecond_chunk032_slice07_valid
  · exact phiSecond_chunk032_tail_valid

theorem phiSecond_chunk033_slice00_valid :
    ((phiSecondCornerRowsChunk033.drop (64 * 0)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk033_slice01_valid :
    ((phiSecondCornerRowsChunk033.drop (64 * 1)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk033_slice02_valid :
    ((phiSecondCornerRowsChunk033.drop (64 * 2)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk033_slice03_valid :
    ((phiSecondCornerRowsChunk033.drop (64 * 3)).take 64).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk033_tail_valid :
    (phiSecondCornerRowsChunk033.drop (64 * 4)).all phiSecondCornerInputOK = true := by native_decide
theorem phiSecond_chunk033_all_valid : phiSecondCornerRowsChunk033.all phiSecondCornerInputOK = true := by
  apply phi_all_true_of_blocks64 phiSecondCornerInputOK phiSecondCornerRowsChunk033 4
  · intro i hi
    interval_cases i
    · exact phiSecond_chunk033_slice00_valid
    · exact phiSecond_chunk033_slice01_valid
    · exact phiSecond_chunk033_slice02_valid
    · exact phiSecond_chunk033_slice03_valid
  · exact phiSecond_chunk033_tail_valid

theorem phiSecondCornerRows_all_valid : phiSecondCornerRows.all phiSecondCornerInputOK = true := by
  simp only [phiSecondCornerRows, List.all_append, phiSecond_chunk000_all_valid, phiSecond_chunk001_all_valid, phiSecond_chunk002_all_valid, phiSecond_chunk003_all_valid, phiSecond_chunk004_all_valid, phiSecond_chunk005_all_valid, phiSecond_chunk006_all_valid, phiSecond_chunk007_all_valid, phiSecond_chunk008_all_valid, phiSecond_chunk009_all_valid, phiSecond_chunk010_all_valid, phiSecond_chunk011_all_valid, phiSecond_chunk012_all_valid, phiSecond_chunk013_all_valid, phiSecond_chunk014_all_valid, phiSecond_chunk015_all_valid, phiSecond_chunk016_all_valid, phiSecond_chunk017_all_valid, phiSecond_chunk018_all_valid, phiSecond_chunk019_all_valid, phiSecond_chunk020_all_valid, phiSecond_chunk021_all_valid, phiSecond_chunk022_all_valid, phiSecond_chunk023_all_valid, phiSecond_chunk024_all_valid, phiSecond_chunk025_all_valid, phiSecond_chunk026_all_valid, phiSecond_chunk027_all_valid, phiSecond_chunk028_all_valid, phiSecond_chunk029_all_valid, phiSecond_chunk030_all_valid, phiSecond_chunk031_all_valid, phiSecond_chunk032_all_valid, phiSecond_chunk033_all_valid, Bool.and_self]

theorem phiSecondCornerRow_valid (r : PhiSecondCornerRecord) (hr : r ∈ phiSecondCornerRows) :
    PhiSecondCornerRecord.Valid r :=
  (phiSecondCornerInputCheck_spec_rows phiSecondCornerRows).mp phiSecondCornerRows_all_valid r hr

/-- Flatten an interval bisection tree into its depth-first leaf sequence. -/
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
