import VerifiedTalmud.Catalog
/-! 24a:6. Keep the namesakes of Rabbi Eliezer ben Yaakov unnumbered. Only the stated reason for a genuine vow is modeled. Reverse the giver and receiver while retaining the two facts about benefits. -/
namespace Talmud.ReciprocityAndARealVow
open Catalog

def words : List String := ["לא", "לעולם", "רבי", "אליעזר", "בן", "יעקב", "ומודה", "רבי", "אליעזר", "בהאי", "דנדרא", "הוי", "משום", "דאמר", "ליה", "לאו", "מלכא", "אנא", "דמהנינא", "לך", "ואת", "לא", "מהנית", "לי"]

abbrev oneSided (give receiveBenefit : Bool) := give && !receiveBenefit
abbrev bindingHere (give receiveBenefit : Bool) : Option Bool := if oneSided give receiveBenefit then some true else none

theorem textualCase (g r : Bool) :
    ((words.drop 2).take 4 = ["רבי", "אליעזר", "בן", "יעקב"] ∧
     (words.drop 6).take 6 = ["ומודה", "רבי", "אליעזר", "בהאי", "דנדרא", "הוי"]) ∧
    (bindingHere g r = some true ↔ g = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

theorem consequence (g r : Bool) :
    ((words.drop 15).take 9 = ["לאו", "מלכא", "אנא", "דמהנינא", "לך", "ואת", "לא", "מהנית", "לי"]) ∧
    (¬ (oneSided g r = true ∧ oneSided r g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.ReciprocityAndARealVow
