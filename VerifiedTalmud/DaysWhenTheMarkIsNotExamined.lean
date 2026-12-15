import VerifiedTalmud.Catalog
/-! 8a:4. The flags mark a festival and a groom’s seven days of feasting. The phrase “on the day it appears” implies that some days the mark is examined. On a festival, or during a groom’s feast, the priest does not examine the mark. -/
namespace Talmud.DaysWhenTheMarkIsNotExamined
open Catalog

def words : List String := ["אמר", "מר", "יש", "יום", "שאתה", "רואה", "בו", "ויש", "יום", "שאי", "אתה", "רואה", "בו"]

abbrev examineNow (festival groom : Bool) : Bool := !festival && !groom

theorem textualCase (f : Bool) :
    ((words.drop 2).take 5 = ["יש", "יום", "שאתה", "רואה", "בו"]) ∧
    (examineNow false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f g : Bool) :
    ((words.drop 7).take 6 = ["ויש", "יום", "שאי", "אתה", "רואה", "בו"]) ∧
    (examineNow true g = false ∧ examineNow f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

end Talmud.DaysWhenTheMarkIsNotExamined
