import CurvatureFormalization.SmallAScaledDataV23
import CurvatureFormalization.DirectIScalarEndpointReplay

/-! Kernel-checkable replay of all 10,567 small-`a` leaves across the three archived covers.
Regenerate with `python3 audit/generate_lean_small_a_replay_v23.py`. -/

namespace CurvatureFormalization

theorem smallA01_chunk000_slice00_valid :
    ((smallA01RowsChunk000.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk000_slice01_valid :
    ((smallA01RowsChunk000.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk000_slice02_valid :
    ((smallA01RowsChunk000.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk000_slice03_valid :
    ((smallA01RowsChunk000.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk000_slice04_valid :
    ((smallA01RowsChunk000.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk000_slice05_valid :
    ((smallA01RowsChunk000.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk000_slice06_valid :
    ((smallA01RowsChunk000.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk000_slice07_valid :
    ((smallA01RowsChunk000.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk000_tail_valid :
    (smallA01RowsChunk000.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk000_all_valid : smallA01RowsChunk000.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk000 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk000_slice00_valid
    · exact smallA01_chunk000_slice01_valid
    · exact smallA01_chunk000_slice02_valid
    · exact smallA01_chunk000_slice03_valid
    · exact smallA01_chunk000_slice04_valid
    · exact smallA01_chunk000_slice05_valid
    · exact smallA01_chunk000_slice06_valid
    · exact smallA01_chunk000_slice07_valid
  · exact smallA01_chunk000_tail_valid

theorem smallA01_chunk001_slice00_valid :
    ((smallA01RowsChunk001.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk001_slice01_valid :
    ((smallA01RowsChunk001.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk001_slice02_valid :
    ((smallA01RowsChunk001.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk001_slice03_valid :
    ((smallA01RowsChunk001.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk001_slice04_valid :
    ((smallA01RowsChunk001.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk001_slice05_valid :
    ((smallA01RowsChunk001.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk001_slice06_valid :
    ((smallA01RowsChunk001.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk001_slice07_valid :
    ((smallA01RowsChunk001.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk001_tail_valid :
    (smallA01RowsChunk001.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk001_all_valid : smallA01RowsChunk001.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk001 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk001_slice00_valid
    · exact smallA01_chunk001_slice01_valid
    · exact smallA01_chunk001_slice02_valid
    · exact smallA01_chunk001_slice03_valid
    · exact smallA01_chunk001_slice04_valid
    · exact smallA01_chunk001_slice05_valid
    · exact smallA01_chunk001_slice06_valid
    · exact smallA01_chunk001_slice07_valid
  · exact smallA01_chunk001_tail_valid

theorem smallA01_chunk002_slice00_valid :
    ((smallA01RowsChunk002.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk002_slice01_valid :
    ((smallA01RowsChunk002.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk002_slice02_valid :
    ((smallA01RowsChunk002.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk002_slice03_valid :
    ((smallA01RowsChunk002.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk002_slice04_valid :
    ((smallA01RowsChunk002.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk002_slice05_valid :
    ((smallA01RowsChunk002.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk002_slice06_valid :
    ((smallA01RowsChunk002.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk002_slice07_valid :
    ((smallA01RowsChunk002.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk002_tail_valid :
    (smallA01RowsChunk002.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk002_all_valid : smallA01RowsChunk002.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk002 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk002_slice00_valid
    · exact smallA01_chunk002_slice01_valid
    · exact smallA01_chunk002_slice02_valid
    · exact smallA01_chunk002_slice03_valid
    · exact smallA01_chunk002_slice04_valid
    · exact smallA01_chunk002_slice05_valid
    · exact smallA01_chunk002_slice06_valid
    · exact smallA01_chunk002_slice07_valid
  · exact smallA01_chunk002_tail_valid

theorem smallA01_chunk003_slice00_valid :
    ((smallA01RowsChunk003.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk003_slice01_valid :
    ((smallA01RowsChunk003.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk003_slice02_valid :
    ((smallA01RowsChunk003.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk003_slice03_valid :
    ((smallA01RowsChunk003.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk003_slice04_valid :
    ((smallA01RowsChunk003.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk003_slice05_valid :
    ((smallA01RowsChunk003.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk003_slice06_valid :
    ((smallA01RowsChunk003.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk003_slice07_valid :
    ((smallA01RowsChunk003.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk003_tail_valid :
    (smallA01RowsChunk003.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk003_all_valid : smallA01RowsChunk003.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk003 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk003_slice00_valid
    · exact smallA01_chunk003_slice01_valid
    · exact smallA01_chunk003_slice02_valid
    · exact smallA01_chunk003_slice03_valid
    · exact smallA01_chunk003_slice04_valid
    · exact smallA01_chunk003_slice05_valid
    · exact smallA01_chunk003_slice06_valid
    · exact smallA01_chunk003_slice07_valid
  · exact smallA01_chunk003_tail_valid

theorem smallA01_chunk004_slice00_valid :
    ((smallA01RowsChunk004.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk004_slice01_valid :
    ((smallA01RowsChunk004.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk004_slice02_valid :
    ((smallA01RowsChunk004.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk004_slice03_valid :
    ((smallA01RowsChunk004.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk004_slice04_valid :
    ((smallA01RowsChunk004.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk004_slice05_valid :
    ((smallA01RowsChunk004.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk004_slice06_valid :
    ((smallA01RowsChunk004.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk004_slice07_valid :
    ((smallA01RowsChunk004.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk004_tail_valid :
    (smallA01RowsChunk004.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk004_all_valid : smallA01RowsChunk004.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk004 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk004_slice00_valid
    · exact smallA01_chunk004_slice01_valid
    · exact smallA01_chunk004_slice02_valid
    · exact smallA01_chunk004_slice03_valid
    · exact smallA01_chunk004_slice04_valid
    · exact smallA01_chunk004_slice05_valid
    · exact smallA01_chunk004_slice06_valid
    · exact smallA01_chunk004_slice07_valid
  · exact smallA01_chunk004_tail_valid

theorem smallA01_chunk005_slice00_valid :
    ((smallA01RowsChunk005.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk005_slice01_valid :
    ((smallA01RowsChunk005.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk005_slice02_valid :
    ((smallA01RowsChunk005.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk005_slice03_valid :
    ((smallA01RowsChunk005.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk005_slice04_valid :
    ((smallA01RowsChunk005.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk005_slice05_valid :
    ((smallA01RowsChunk005.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk005_slice06_valid :
    ((smallA01RowsChunk005.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk005_slice07_valid :
    ((smallA01RowsChunk005.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk005_tail_valid :
    (smallA01RowsChunk005.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk005_all_valid : smallA01RowsChunk005.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk005 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk005_slice00_valid
    · exact smallA01_chunk005_slice01_valid
    · exact smallA01_chunk005_slice02_valid
    · exact smallA01_chunk005_slice03_valid
    · exact smallA01_chunk005_slice04_valid
    · exact smallA01_chunk005_slice05_valid
    · exact smallA01_chunk005_slice06_valid
    · exact smallA01_chunk005_slice07_valid
  · exact smallA01_chunk005_tail_valid

theorem smallA01_chunk006_slice00_valid :
    ((smallA01RowsChunk006.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk006_slice01_valid :
    ((smallA01RowsChunk006.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk006_slice02_valid :
    ((smallA01RowsChunk006.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk006_slice03_valid :
    ((smallA01RowsChunk006.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk006_slice04_valid :
    ((smallA01RowsChunk006.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk006_slice05_valid :
    ((smallA01RowsChunk006.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk006_slice06_valid :
    ((smallA01RowsChunk006.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk006_slice07_valid :
    ((smallA01RowsChunk006.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk006_tail_valid :
    (smallA01RowsChunk006.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk006_all_valid : smallA01RowsChunk006.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk006 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk006_slice00_valid
    · exact smallA01_chunk006_slice01_valid
    · exact smallA01_chunk006_slice02_valid
    · exact smallA01_chunk006_slice03_valid
    · exact smallA01_chunk006_slice04_valid
    · exact smallA01_chunk006_slice05_valid
    · exact smallA01_chunk006_slice06_valid
    · exact smallA01_chunk006_slice07_valid
  · exact smallA01_chunk006_tail_valid

theorem smallA01_chunk007_slice00_valid :
    ((smallA01RowsChunk007.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk007_slice01_valid :
    ((smallA01RowsChunk007.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk007_slice02_valid :
    ((smallA01RowsChunk007.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk007_slice03_valid :
    ((smallA01RowsChunk007.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk007_slice04_valid :
    ((smallA01RowsChunk007.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk007_slice05_valid :
    ((smallA01RowsChunk007.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk007_slice06_valid :
    ((smallA01RowsChunk007.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk007_slice07_valid :
    ((smallA01RowsChunk007.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk007_tail_valid :
    (smallA01RowsChunk007.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk007_all_valid : smallA01RowsChunk007.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk007 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk007_slice00_valid
    · exact smallA01_chunk007_slice01_valid
    · exact smallA01_chunk007_slice02_valid
    · exact smallA01_chunk007_slice03_valid
    · exact smallA01_chunk007_slice04_valid
    · exact smallA01_chunk007_slice05_valid
    · exact smallA01_chunk007_slice06_valid
    · exact smallA01_chunk007_slice07_valid
  · exact smallA01_chunk007_tail_valid

theorem smallA01_chunk008_slice00_valid :
    ((smallA01RowsChunk008.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk008_slice01_valid :
    ((smallA01RowsChunk008.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk008_slice02_valid :
    ((smallA01RowsChunk008.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk008_slice03_valid :
    ((smallA01RowsChunk008.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk008_slice04_valid :
    ((smallA01RowsChunk008.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk008_slice05_valid :
    ((smallA01RowsChunk008.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk008_slice06_valid :
    ((smallA01RowsChunk008.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk008_slice07_valid :
    ((smallA01RowsChunk008.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk008_tail_valid :
    (smallA01RowsChunk008.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk008_all_valid : smallA01RowsChunk008.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk008 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk008_slice00_valid
    · exact smallA01_chunk008_slice01_valid
    · exact smallA01_chunk008_slice02_valid
    · exact smallA01_chunk008_slice03_valid
    · exact smallA01_chunk008_slice04_valid
    · exact smallA01_chunk008_slice05_valid
    · exact smallA01_chunk008_slice06_valid
    · exact smallA01_chunk008_slice07_valid
  · exact smallA01_chunk008_tail_valid

theorem smallA01_chunk009_slice00_valid :
    ((smallA01RowsChunk009.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk009_slice01_valid :
    ((smallA01RowsChunk009.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk009_slice02_valid :
    ((smallA01RowsChunk009.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk009_slice03_valid :
    ((smallA01RowsChunk009.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk009_slice04_valid :
    ((smallA01RowsChunk009.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk009_slice05_valid :
    ((smallA01RowsChunk009.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk009_slice06_valid :
    ((smallA01RowsChunk009.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk009_slice07_valid :
    ((smallA01RowsChunk009.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk009_tail_valid :
    (smallA01RowsChunk009.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk009_all_valid : smallA01RowsChunk009.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk009 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk009_slice00_valid
    · exact smallA01_chunk009_slice01_valid
    · exact smallA01_chunk009_slice02_valid
    · exact smallA01_chunk009_slice03_valid
    · exact smallA01_chunk009_slice04_valid
    · exact smallA01_chunk009_slice05_valid
    · exact smallA01_chunk009_slice06_valid
    · exact smallA01_chunk009_slice07_valid
  · exact smallA01_chunk009_tail_valid

theorem smallA01_chunk010_slice00_valid :
    ((smallA01RowsChunk010.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk010_slice01_valid :
    ((smallA01RowsChunk010.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk010_slice02_valid :
    ((smallA01RowsChunk010.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk010_slice03_valid :
    ((smallA01RowsChunk010.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk010_slice04_valid :
    ((smallA01RowsChunk010.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk010_slice05_valid :
    ((smallA01RowsChunk010.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk010_slice06_valid :
    ((smallA01RowsChunk010.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk010_slice07_valid :
    ((smallA01RowsChunk010.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk010_tail_valid :
    (smallA01RowsChunk010.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk010_all_valid : smallA01RowsChunk010.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk010 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk010_slice00_valid
    · exact smallA01_chunk010_slice01_valid
    · exact smallA01_chunk010_slice02_valid
    · exact smallA01_chunk010_slice03_valid
    · exact smallA01_chunk010_slice04_valid
    · exact smallA01_chunk010_slice05_valid
    · exact smallA01_chunk010_slice06_valid
    · exact smallA01_chunk010_slice07_valid
  · exact smallA01_chunk010_tail_valid

theorem smallA01_chunk011_slice00_valid :
    ((smallA01RowsChunk011.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk011_slice01_valid :
    ((smallA01RowsChunk011.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk011_slice02_valid :
    ((smallA01RowsChunk011.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk011_slice03_valid :
    ((smallA01RowsChunk011.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk011_slice04_valid :
    ((smallA01RowsChunk011.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk011_slice05_valid :
    ((smallA01RowsChunk011.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk011_slice06_valid :
    ((smallA01RowsChunk011.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk011_slice07_valid :
    ((smallA01RowsChunk011.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk011_tail_valid :
    (smallA01RowsChunk011.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk011_all_valid : smallA01RowsChunk011.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk011 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk011_slice00_valid
    · exact smallA01_chunk011_slice01_valid
    · exact smallA01_chunk011_slice02_valid
    · exact smallA01_chunk011_slice03_valid
    · exact smallA01_chunk011_slice04_valid
    · exact smallA01_chunk011_slice05_valid
    · exact smallA01_chunk011_slice06_valid
    · exact smallA01_chunk011_slice07_valid
  · exact smallA01_chunk011_tail_valid

theorem smallA01_chunk012_slice00_valid :
    ((smallA01RowsChunk012.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk012_slice01_valid :
    ((smallA01RowsChunk012.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk012_slice02_valid :
    ((smallA01RowsChunk012.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk012_slice03_valid :
    ((smallA01RowsChunk012.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk012_slice04_valid :
    ((smallA01RowsChunk012.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk012_slice05_valid :
    ((smallA01RowsChunk012.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk012_slice06_valid :
    ((smallA01RowsChunk012.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk012_slice07_valid :
    ((smallA01RowsChunk012.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk012_tail_valid :
    (smallA01RowsChunk012.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk012_all_valid : smallA01RowsChunk012.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk012 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk012_slice00_valid
    · exact smallA01_chunk012_slice01_valid
    · exact smallA01_chunk012_slice02_valid
    · exact smallA01_chunk012_slice03_valid
    · exact smallA01_chunk012_slice04_valid
    · exact smallA01_chunk012_slice05_valid
    · exact smallA01_chunk012_slice06_valid
    · exact smallA01_chunk012_slice07_valid
  · exact smallA01_chunk012_tail_valid

theorem smallA01_chunk013_slice00_valid :
    ((smallA01RowsChunk013.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk013_slice01_valid :
    ((smallA01RowsChunk013.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk013_slice02_valid :
    ((smallA01RowsChunk013.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk013_slice03_valid :
    ((smallA01RowsChunk013.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk013_slice04_valid :
    ((smallA01RowsChunk013.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk013_slice05_valid :
    ((smallA01RowsChunk013.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk013_slice06_valid :
    ((smallA01RowsChunk013.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk013_slice07_valid :
    ((smallA01RowsChunk013.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk013_tail_valid :
    (smallA01RowsChunk013.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk013_all_valid : smallA01RowsChunk013.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk013 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk013_slice00_valid
    · exact smallA01_chunk013_slice01_valid
    · exact smallA01_chunk013_slice02_valid
    · exact smallA01_chunk013_slice03_valid
    · exact smallA01_chunk013_slice04_valid
    · exact smallA01_chunk013_slice05_valid
    · exact smallA01_chunk013_slice06_valid
    · exact smallA01_chunk013_slice07_valid
  · exact smallA01_chunk013_tail_valid

theorem smallA01_chunk014_slice00_valid :
    ((smallA01RowsChunk014.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk014_slice01_valid :
    ((smallA01RowsChunk014.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk014_slice02_valid :
    ((smallA01RowsChunk014.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk014_slice03_valid :
    ((smallA01RowsChunk014.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk014_slice04_valid :
    ((smallA01RowsChunk014.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk014_slice05_valid :
    ((smallA01RowsChunk014.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk014_slice06_valid :
    ((smallA01RowsChunk014.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk014_slice07_valid :
    ((smallA01RowsChunk014.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk014_tail_valid :
    (smallA01RowsChunk014.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk014_all_valid : smallA01RowsChunk014.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk014 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk014_slice00_valid
    · exact smallA01_chunk014_slice01_valid
    · exact smallA01_chunk014_slice02_valid
    · exact smallA01_chunk014_slice03_valid
    · exact smallA01_chunk014_slice04_valid
    · exact smallA01_chunk014_slice05_valid
    · exact smallA01_chunk014_slice06_valid
    · exact smallA01_chunk014_slice07_valid
  · exact smallA01_chunk014_tail_valid

theorem smallA01_chunk015_slice00_valid :
    ((smallA01RowsChunk015.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk015_slice01_valid :
    ((smallA01RowsChunk015.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk015_slice02_valid :
    ((smallA01RowsChunk015.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk015_slice03_valid :
    ((smallA01RowsChunk015.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk015_slice04_valid :
    ((smallA01RowsChunk015.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk015_slice05_valid :
    ((smallA01RowsChunk015.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk015_slice06_valid :
    ((smallA01RowsChunk015.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk015_slice07_valid :
    ((smallA01RowsChunk015.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk015_tail_valid :
    (smallA01RowsChunk015.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk015_all_valid : smallA01RowsChunk015.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk015 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk015_slice00_valid
    · exact smallA01_chunk015_slice01_valid
    · exact smallA01_chunk015_slice02_valid
    · exact smallA01_chunk015_slice03_valid
    · exact smallA01_chunk015_slice04_valid
    · exact smallA01_chunk015_slice05_valid
    · exact smallA01_chunk015_slice06_valid
    · exact smallA01_chunk015_slice07_valid
  · exact smallA01_chunk015_tail_valid

theorem smallA01_chunk016_slice00_valid :
    ((smallA01RowsChunk016.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk016_slice01_valid :
    ((smallA01RowsChunk016.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk016_slice02_valid :
    ((smallA01RowsChunk016.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk016_slice03_valid :
    ((smallA01RowsChunk016.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk016_slice04_valid :
    ((smallA01RowsChunk016.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk016_slice05_valid :
    ((smallA01RowsChunk016.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk016_slice06_valid :
    ((smallA01RowsChunk016.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk016_slice07_valid :
    ((smallA01RowsChunk016.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk016_tail_valid :
    (smallA01RowsChunk016.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk016_all_valid : smallA01RowsChunk016.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk016 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk016_slice00_valid
    · exact smallA01_chunk016_slice01_valid
    · exact smallA01_chunk016_slice02_valid
    · exact smallA01_chunk016_slice03_valid
    · exact smallA01_chunk016_slice04_valid
    · exact smallA01_chunk016_slice05_valid
    · exact smallA01_chunk016_slice06_valid
    · exact smallA01_chunk016_slice07_valid
  · exact smallA01_chunk016_tail_valid

theorem smallA01_chunk017_slice00_valid :
    ((smallA01RowsChunk017.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk017_slice01_valid :
    ((smallA01RowsChunk017.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk017_slice02_valid :
    ((smallA01RowsChunk017.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk017_slice03_valid :
    ((smallA01RowsChunk017.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk017_slice04_valid :
    ((smallA01RowsChunk017.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk017_slice05_valid :
    ((smallA01RowsChunk017.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk017_slice06_valid :
    ((smallA01RowsChunk017.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk017_slice07_valid :
    ((smallA01RowsChunk017.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk017_tail_valid :
    (smallA01RowsChunk017.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk017_all_valid : smallA01RowsChunk017.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk017 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk017_slice00_valid
    · exact smallA01_chunk017_slice01_valid
    · exact smallA01_chunk017_slice02_valid
    · exact smallA01_chunk017_slice03_valid
    · exact smallA01_chunk017_slice04_valid
    · exact smallA01_chunk017_slice05_valid
    · exact smallA01_chunk017_slice06_valid
    · exact smallA01_chunk017_slice07_valid
  · exact smallA01_chunk017_tail_valid

theorem smallA01_chunk018_slice00_valid :
    ((smallA01RowsChunk018.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk018_slice01_valid :
    ((smallA01RowsChunk018.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk018_slice02_valid :
    ((smallA01RowsChunk018.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk018_slice03_valid :
    ((smallA01RowsChunk018.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk018_slice04_valid :
    ((smallA01RowsChunk018.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk018_slice05_valid :
    ((smallA01RowsChunk018.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk018_slice06_valid :
    ((smallA01RowsChunk018.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk018_slice07_valid :
    ((smallA01RowsChunk018.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk018_tail_valid :
    (smallA01RowsChunk018.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk018_all_valid : smallA01RowsChunk018.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk018 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk018_slice00_valid
    · exact smallA01_chunk018_slice01_valid
    · exact smallA01_chunk018_slice02_valid
    · exact smallA01_chunk018_slice03_valid
    · exact smallA01_chunk018_slice04_valid
    · exact smallA01_chunk018_slice05_valid
    · exact smallA01_chunk018_slice06_valid
    · exact smallA01_chunk018_slice07_valid
  · exact smallA01_chunk018_tail_valid

theorem smallA01_chunk019_slice00_valid :
    ((smallA01RowsChunk019.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk019_slice01_valid :
    ((smallA01RowsChunk019.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk019_slice02_valid :
    ((smallA01RowsChunk019.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk019_slice03_valid :
    ((smallA01RowsChunk019.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk019_slice04_valid :
    ((smallA01RowsChunk019.drop (64 * 4)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk019_slice05_valid :
    ((smallA01RowsChunk019.drop (64 * 5)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk019_slice06_valid :
    ((smallA01RowsChunk019.drop (64 * 6)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk019_slice07_valid :
    ((smallA01RowsChunk019.drop (64 * 7)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk019_tail_valid :
    (smallA01RowsChunk019.drop (64 * 8)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk019_all_valid : smallA01RowsChunk019.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk019 8
  · intro i hi
    interval_cases i
    · exact smallA01_chunk019_slice00_valid
    · exact smallA01_chunk019_slice01_valid
    · exact smallA01_chunk019_slice02_valid
    · exact smallA01_chunk019_slice03_valid
    · exact smallA01_chunk019_slice04_valid
    · exact smallA01_chunk019_slice05_valid
    · exact smallA01_chunk019_slice06_valid
    · exact smallA01_chunk019_slice07_valid
  · exact smallA01_chunk019_tail_valid

theorem smallA01_chunk020_slice00_valid :
    ((smallA01RowsChunk020.drop (64 * 0)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk020_slice01_valid :
    ((smallA01RowsChunk020.drop (64 * 1)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk020_slice02_valid :
    ((smallA01RowsChunk020.drop (64 * 2)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk020_slice03_valid :
    ((smallA01RowsChunk020.drop (64 * 3)).take 64).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk020_tail_valid :
    (smallA01RowsChunk020.drop (64 * 4)).all smallAScaledInputOK = true := by native_decide
theorem smallA01_chunk020_all_valid : smallA01RowsChunk020.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA01RowsChunk020 4
  · intro i hi
    interval_cases i
    · exact smallA01_chunk020_slice00_valid
    · exact smallA01_chunk020_slice01_valid
    · exact smallA01_chunk020_slice02_valid
    · exact smallA01_chunk020_slice03_valid
  · exact smallA01_chunk020_tail_valid

theorem smallA01Rows_all_valid : smallA01Rows.all smallAScaledInputOK = true := by
  simp only [smallA01Rows, List.all_append, smallA01_chunk000_all_valid, smallA01_chunk001_all_valid, smallA01_chunk002_all_valid, smallA01_chunk003_all_valid, smallA01_chunk004_all_valid, smallA01_chunk005_all_valid, smallA01_chunk006_all_valid, smallA01_chunk007_all_valid, smallA01_chunk008_all_valid, smallA01_chunk009_all_valid, smallA01_chunk010_all_valid, smallA01_chunk011_all_valid, smallA01_chunk012_all_valid, smallA01_chunk013_all_valid, smallA01_chunk014_all_valid, smallA01_chunk015_all_valid, smallA01_chunk016_all_valid, smallA01_chunk017_all_valid, smallA01_chunk018_all_valid, smallA01_chunk019_all_valid, smallA01_chunk020_all_valid, Bool.and_self]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem smallA01Rows_boxes_match_archive :
    smallA01Rows.map SmallAScaledRecord.box =
      archiveBoxLeaves ArchiveCertificateData.auxiliaryISmallA01To1Cover := by
  native_decide

theorem smallA01_all_leaves_certified :
    ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf
      ArchiveCertificateData.auxiliaryISmallA01To1Cover :=
  allLeavesHaveSmallAScaledScalarLeaf_of_verified_rows
    ArchiveCertificateData.auxiliaryISmallA01To1Cover smallA01Rows smallA01Rows_all_valid smallA01Rows_boxes_match_archive

theorem smallA1To10_chunk000_tail_valid :
    (smallA1To10RowsChunk000.drop (64 * 0)).all smallAScaledInputOK = true := by native_decide
theorem smallA1To10_chunk000_all_valid : smallA1To10RowsChunk000.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA1To10RowsChunk000 0
  · intro i hi
    interval_cases i
  · exact smallA1To10_chunk000_tail_valid

theorem smallA1To10Rows_all_valid : smallA1To10Rows.all smallAScaledInputOK = true := by
  simp only [smallA1To10Rows, List.all_append, smallA1To10_chunk000_all_valid]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem smallA1To10Rows_boxes_match_archive :
    smallA1To10Rows.map SmallAScaledRecord.box =
      archiveBoxLeaves ArchiveCertificateData.auxiliaryISmallA1To10Cover := by
  native_decide

theorem smallA1To10_all_leaves_certified :
    ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf
      ArchiveCertificateData.auxiliaryISmallA1To10Cover :=
  allLeavesHaveSmallAScaledScalarLeaf_of_verified_rows
    ArchiveCertificateData.auxiliaryISmallA1To10Cover smallA1To10Rows smallA1To10Rows_all_valid smallA1To10Rows_boxes_match_archive

theorem smallA10To100_chunk000_tail_valid :
    (smallA10To100RowsChunk000.drop (64 * 0)).all smallAScaledInputOK = true := by native_decide
theorem smallA10To100_chunk000_all_valid : smallA10To100RowsChunk000.all smallAScaledInputOK = true := by
  apply all_true_of_blocks64 smallAScaledInputOK smallA10To100RowsChunk000 0
  · intro i hi
    interval_cases i
  · exact smallA10To100_chunk000_tail_valid

theorem smallA10To100Rows_all_valid : smallA10To100Rows.all smallAScaledInputOK = true := by
  simp only [smallA10To100Rows, List.all_append, smallA10To100_chunk000_all_valid]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem smallA10To100Rows_boxes_match_archive :
    smallA10To100Rows.map SmallAScaledRecord.box =
      archiveBoxLeaves ArchiveCertificateData.auxiliaryISmallA10To100Cover := by
  native_decide

theorem smallA10To100_all_leaves_certified :
    ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf
      ArchiveCertificateData.auxiliaryISmallA10To100Cover :=
  allLeavesHaveSmallAScaledScalarLeaf_of_verified_rows
    ArchiveCertificateData.auxiliaryISmallA10To100Cover smallA10To100Rows smallA10To100Rows_all_valid smallA10To100Rows_boxes_match_archive

/-- Unconditional regional positivity on `(0, 1/20] × [1/10, 1]`. -/
theorem auxiliaryI_positive_on_smallA01 :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      (1 : ℝ) / 10 ≤ b → b ≤ 1 → 0 < auxiliaryIOnSeriesModel a b :=
  auxiliaryI_positive_on_smallA01_from_scaled_leaves smallA01_all_leaves_certified

/-- Unconditional regional positivity on `(0, 1/20] × [1, 10]`. -/
theorem auxiliaryI_positive_on_smallA1To10 :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      1 ≤ b → b ≤ 10 → 0 < auxiliaryIOnSeriesModel a b :=
  auxiliaryI_positive_on_smallA1To10_from_scaled_leaves smallA1To10_all_leaves_certified

/-- Unconditional regional positivity on `(0, 1/20] × [10, 100]`. -/
theorem auxiliaryI_positive_on_smallA10To100 :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      10 ≤ b → b ≤ 100 → 0 < auxiliaryIOnSeriesModel a b :=
  auxiliaryI_positive_on_smallA10To100_from_scaled_leaves smallA10To100_all_leaves_certified

end CurvatureFormalization
