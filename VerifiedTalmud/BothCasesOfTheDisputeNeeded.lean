import VerifiedTalmud.Catalog
/-! 80a:7–8. The flags mark that Rabbi Eliezer’s view is applied and that atonement was already achieved through the blood. His permission depends on the atonement having been done. Same flags. The Rabbis disqualify the rest, whatever the state of atonement. -/
namespace Talmud.BothCasesOfTheDisputeNeeded
open Catalog

def paragraph7 : List String := ["וצריכא", "דאי", "איתמר", "בהא", "בהא", "קא\"ר", "אליעזר", "משום", "דאיתעביד", "ביה", "כפרתו", "אבל", "בהא", "אימא", "מודי", "להו", "לרבנן"]
def paragraph8 : List String := ["ואי", "איתמר", "בהא", "בהא", "קאמרי", "רבנן", "אבל", "בהא", "אימא", "מודו", "לרבי", "אליעזר", "צריכא"]

def words : List String := paragraph7 ++ paragraph8
abbrev restAllowed (eliezerView atonementDone : Bool) : Bool := eliezerView && atonementDone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["אליעזר"]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 4 = ["משום", "דאיתעביד", "ביה", "כפרתו"]) ∧
    (restAllowed e a = true → a = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 3 = ["בהא", "קאמרי", "רבנן"]) ∧
    (restAllowed false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BothCasesOfTheDisputeNeeded
