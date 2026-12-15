import VerifiedTalmud.Catalog
import VerifiedTalmud.LevisLeftoverThanksOffering
/-! 80b:9–10. For a personal undertaking, the added animal serves as the offering or as its guarantee. The bread accompanies the actual thanks offering. Test the proposed roles only. When the original survives there is no personal guarantee to assign to the added animal. -/
namespace Talmud.ConditionalBreadForTheSurvivingAnimal
open Catalog

def paragraph9 : List String := ["היכי", "דמי", "אי", "דאמר", "עלי", "לא", "סגיא", "דלא", "מייתי", "ליה", "בהמה", "אחרינא", "ולחם", "ולימא", "אי", "הך", "דקיימא", "תמורה", "היא", "הא", "תודה", "והא", "לחמה", "אי", "הך", "דקיימא", "תודה", "היא", "הא", "לחמה", "והא", "תיהוי", "אחריות"]
def paragraph10 : List String := ["לא", "צריכא", "דאמר", "הרי", "זו"]

def words : List String := paragraph9 ++ paragraph10
abbrev usable (personal survivorOriginal : Bool) := !survivorOriginal || personal

abbrev parallelWords := (words.drop 12).take 20

theorem textualCase (original : Bool) :
    ((words.drop 14).take 9 = ["אי", "הך", "דקיימא", "תמורה", "היא", "הא", "תודה", "והא", "לחמה"] ∧
     (words.drop 23).take 10 = ["אי", "הך", "דקיימא", "תודה", "היא", "הא", "לחמה", "והא", "תיהוי", "אחריות"] ∧
     parallelWords = ((Talmud.LevisLeftoverThanksOffering.paragraph13).drop 2).take 20) ∧
    (usable true original = true) := by
  refine ⟨by decide, ?_⟩
  cases original <;> decide

theorem consequence (o : Bool) :
    ((words.drop 33).take 5 = ["לא", "צריכא", "דאמר", "הרי", "זו"]) ∧
    (usable false o = false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ConditionalBreadForTheSurvivingAnimal
