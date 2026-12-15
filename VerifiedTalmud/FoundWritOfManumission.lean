import VerifiedTalmud.Catalog
/-! 19a:10–11. The flags mark that the master admits writing it and that it was found in the marketplace. It is returned to the slave only when the master admits; otherwise to neither. Months are numbered from Nisan as 1, so Tishrei is 7: written in Nisan and given in Tishrei is a gap of six months, in which the slave may have bought property. -/
namespace Talmud.FoundWritOfManumission
open Catalog

def paragraph10 : List String := ["שחרורי", "עבדים", "וכו':", "ת\"ר", "מצא", "שטר", "שחרור", "בשוק", "בזמן", "שהרב", "מודה", "יחזיר", "לעבד", "אין", "הרב", "מודה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"]
def paragraph11 : List String := ["בזמן", "שהרב", "מודה", "מיהא", "יחזיר", "לעבד", "ואמאי", "ניחוש", "שמא", "כתב", "ליתן", "לו", "בניסן", "ולא", "נתן", "לו", "עד", "תשרי", "ואזל", "עבדא", "וקנה", "נכסין", "מניסן", "ועד", "תשרי", "ואזיל", "הרב", "וזבנינהו", "ומפיק", "ליה", "לשחרור", "דכתב", "בניסן", "וקא", "טריף", "לקוחות", "שלא", "כדין"]

def words : List String := paragraph10 ++ paragraph11
abbrev returnToSlave (masterAdmits found : Bool) : Bool := masterAdmits && found
abbrev monthsBetween (written handed : Nat) : Nat := handed - written

theorem textualCase (a f : Bool) :
    ((words.drop 8).take 5 = ["בזמן", "שהרב", "מודה", "יחזיר", "לעבד"]) ∧
    (returnToSlave a f = true ↔ a = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

theorem consequence (w g : Nat) :
    ((words.drop 30).take 10 = ["שמא", "כתב", "ליתן", "לו", "בניסן", "ולא", "נתן", "לו", "עד", "תשרי"]) ∧
    (w = 1 → g = 7 → monthsBetween w g = 6) := by
  refine ⟨by decide, ?_⟩
  unfold monthsBetween
  omega

end Talmud.FoundWritOfManumission
