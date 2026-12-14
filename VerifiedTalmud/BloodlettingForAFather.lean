import VerifiedTalmud.Catalog
/-! 84b:12–13. The exemption for striking an animal for healing is carried over to a person. He wounds, but for healing. Rav Mattana derives it from “love your neighbor as yourself”; Rav Dimi bar Ḥinnana, who has no catalog entry, derives it from the juxtaposition. -/
namespace Talmud.BloodlettingForAFather
open Catalog

def paragraph12 : List String := ["מה", "מכה", "בהמה", "לרפואה", "פטור", "אף", "מכה", "אדם", "לרפואה", "פטור"]
def paragraph13 : List String := ["דאיבעיא", "להו", "בן", "מהו", "שיקיז", "דם", "לאביו", "רב", "מתנא", "אמר", "(ויקרא", "יט,", "יח)", "ואהבת", "לרעך", "כמוך", "רב", "דימי", "בר", "חיננא", "אמר", "מכה", "אדם", "ומכה", "בהמה", "מה", "מכה", "בהמה", "לרפואה", "פטור", "אף", "מכה", "אדם", "לרפואה", "פטור"]

def words : List String := paragraph12 ++ paragraph13
abbrev liable (wounds forHealing : Bool) : Bool := wounds && !forHealing

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 17).take 3 = ["רב", "מתנא", "אמר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 0).take 10 = ["מה", "מכה", "בהמה", "לרפואה", "פטור", "אף", "מכה", "אדם", "לרפואה", "פטור"]) ∧
    (liable w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-matenah» = true ∧
     (words.drop 12).take 5 = ["בן", "מהו", "שיקיז", "דם", "לאביו"]) ∧
    (liable true true = false ∧ liable true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodlettingForAFather
