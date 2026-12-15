import VerifiedTalmud.Catalog
/-! 14a:6. Hallel is not recited for a miracle outside the Land of Israel. The first flag is that the miracle happened in the Land; the second that the occasion is Purim. Before Israel entered the Land, all lands were fit for song. The first flag is that the miracle preceded the entry into the Land; the second that it happened in the Land. -/
namespace Talmud.NoHallelForAMiracleAbroad
open Catalog

def words : List String := ["אי", "הכי", "הלל", "נמי", "נימא", "לפי", "שאין", "אומרים", "הלל", "על", "נס", "שבחוצה", "לארץ", "יציאת", "מצרים", "דנס", "שבחוצה", "לארץ", "היכי", "אמרינן", "שירה"]

abbrev saysHallel (inLand isPurim : Bool) : Bool := inLand && !isPurim
abbrev exodusSong (beforeEntry inLand : Bool) : Bool := beforeEntry || inLand

theorem textualCase (p : Bool) :
    ((words.drop 5).take 8 = ["לפי", "שאין", "אומרים", "הלל", "על", "נס", "שבחוצה", "לארץ"]) ∧
    (saysHallel false p = false ∧ saysHallel true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l : Bool) :
    ((words.drop 13).take 8 = ["יציאת", "מצרים", "דנס", "שבחוצה", "לארץ", "היכי", "אמרינן", "שירה"]) ∧
    (exodusSong true l = true ∧ exodusSong false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NoHallelForAMiracleAbroad
