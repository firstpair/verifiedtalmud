import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnintendedCertainty
open Catalog
set_option autoImplicit false

def incidental (p : Person) (d i v : Prop) := p=«rava» ∧ ((v ↔ d ∨ i))

def attribution5 : List String := ["והא", "למה", "לי", "קרא", "דבר", "שאין", "מתכוין", "הוא", "ודבר", "שאין", "מתכוין", "מותר", "אמר", "אביי", "לא", "נצרכא", "אלא", "לרבי", "יהודה", "דאמר", "דבר", "שאין", "מתכוין", "אסור", "ורבא", "אמר", "אפילו", "תימא", "רבי", "שמעון", "ומודה", "רבי", "שמעון", "בפסיק", "רישיה", "ולא", "ימות", "ואביי", "לית", "ליה", "האי", "סברא", "והא", "אביי", "ורבא", "דאמרי", "תרווייהו", "מודה", "ר'", "שמעון", "בפסיק", "רישיה", "ולא", "ימות", "לבתר", "דשמעיה", "מרבא", "סברה"]
def attribution6 : List String := ["ואביי", "אליבא", "דרבי", "שמעון", "האי", "בשר", "מאי", "עביד", "ליה", "אמר", "רב", "עמרם", "באומר", "לקוץ", "בהרתו", "הוא", "מתכוין"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution5.drop 12).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution5.drop 17).take 2 = ["לרבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution5.drop 27).take 3 = ["תימא", "רבי", "שמעון"]) else
  if p = «rav-amram» then decide ((attribution6.drop 10).take 2 = ["רב", "עמרם"]) else
  false

theorem inevitable (d i v : Prop) (h : incidental «rava» d i v) : (participant «abaye» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rav-amram» = true) ∧
    ((¬d ∧ v ↔ ¬d ∧ i) ∧ (¬v → ¬i)) := by
  refine ⟨by decide, ?_⟩
  unfold incidental at *
  grind

theorem reconciliation (d i v : Prop) (h : incidental «rava» d i v) : (participant «abaye» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rav-amram» = true) ∧
    (((v ↔ d) ↔ (i → d))) := by
  refine ⟨by decide, ?_⟩
  unfold incidental at *
  grind

end Talmud.UnintendedCertainty
