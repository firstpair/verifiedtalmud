import VerifiedTalmud.Catalog
/-! 112b:7. The answer to Rabbi Yohanan ben Nuri concerns only the consent requirement in the Mishnah. -/
namespace Talmud.ConsentInNuriQuestion
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "בן", "נורי", "מפני", "מה", "האשה", "שנתחרשה", "יוצאה", "והאיש", "שנתחרש", "אינו", "מוציא", "אמרו", "לו", "אינו", "דומה", "האיש", "המגרש", "לאשה", "המתגרשת", "שהאשה", "יוצאה", "לרצונה", "ושלא", "לרצונה", "והאיש", "אינו", "מוציא", "אלא", "לרצונו"]

def named (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 1).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  false
def consentMet (initiator willing : Bool) := !initiator || willing

theorem asymmetry (w : Bool) :
    named «rabbi-yohanan-b-nuri» = true ∧
    (words.drop 22).take 5 = ["שהאשה", "יוצאה", "לרצונה", "ושלא", "לרצונה"] ∧
    (words.drop 27).take 5 = ["והאיש", "אינו", "מוציא", "אלא", "לרצונו"] ∧
    (consentMet true w ≠ consentMet false w ↔ w = false) := by
  cases w <;> decide

theorem joint (h w : Bool) :
    named «rabbi-yohanan-b-nuri» = true ∧
    (words.drop 16).take 6 = ["אינו", "דומה", "האיש", "המגרש", "לאשה", "המתגרשת"] ∧
    ((consentMet true h && consentMet false w) = true ↔ h = true) := by
  cases h <;> cases w <;> decide

end Talmud.ConsentInNuriQuestion
