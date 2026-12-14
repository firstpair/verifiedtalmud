import VerifiedTalmud.Catalog
/-! 31b:14–16. The flag says the person was created from the earth (the man), as against from a rib (the woman). Trait 0 is facing down, 1 accepting appeasement, 2 a pleasant voice. Each looks to the place from which it was created. The voice belongs to the one not created from the earth, the woman. -/
namespace Talmud.FromThePlaceEachWasCreated
open Catalog

def paragraph14 : List String := ["ומפני", "מה", "איש", "פניו", "למטה", "ואשה", "פניה", "למעלה", "כלפי", "האיש", "זה", "ממקום", "שנברא", "וזו", "ממקום", "שנבראת"]
def paragraph15 : List String := ["ומפני", "מה", "האיש", "מקבל", "פיוס", "ואין", "אשה", "מקבלת", "פיוס", "זה", "ממקום", "שנברא", "וזו", "ממקום", "שנבראת"]
def paragraph16 : List String := ["מפני", "מה", "אשה", "קולה", "ערב", "ואין", "איש", "קולו", "ערב", "זה", "ממקום", "שנברא", "וזו", "ממקום", "שנבראת", "שנאמר", "(שיר", "השירים", "ב", ")", "כי", "קולך", "ערב", "ומראך", "נאוה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev hasTrait (fromEarth : Bool) (trait : Nat) : Bool := if trait = 2 then !fromEarth else fromEarth

theorem textualCase  :
    ((words.drop 0).take 8 = ["ומפני", "מה", "איש", "פניו", "למטה", "ואשה", "פניה", "למעלה"]) ∧
    (hasTrait true 0 = true ∧ hasTrait false 0 = false ∧ hasTrait true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 31).take 9 = ["מפני", "מה", "אשה", "קולה", "ערב", "ואין", "איש", "קולו", "ערב"]) ∧
    (hasTrait a 2 = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FromThePlaceEachWasCreated
