import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InevitableEffect
open Catalog
set_option autoImplicit false

def intent (p : Person) (i g e : Prop) := p=«rava» ∧ ((e ↔ i ∨ g))

def attribution3 : List String := ["אמר", "אביי", "לא", "נצרכא", "אלא", "לרבי", "יהודה", "דאמר", "דבר", "שאין", "מתכוין", "אסור", "רבא", "אמר", "אפילו", "תימא", "ר\"ש", "מודה", "ר\"ש", "בפסיק", "רישיה", "ולא", "ימות", "ואביי", "לית", "ליה", "האי", "סברא", "והא", "אביי", "ורבא", "דאמרי", "תרוייהו", "מודה", "רבי", "שמעון", "בפסיק", "רישיה", "ולא", "ימות", "בתר", "דשמעה", "מרבא", "סברה"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution3.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution3.drop 5).take 2 = ["לרבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution3.drop 34).take 2 = ["רבי", "שמעון"]) else
  false

theorem application (g : Prop) : (participant «abaye» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((intent «rava» False g True ∧ intent «rava» True g True) ↔ g) := by
  refine ⟨by decide, ?_⟩
  unfold intent at *
  grind

theorem vary (i e : Prop) : (participant «abaye» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((intent «rava» i False e ∧ intent «rava» i True e) ↔ i ∧ e) := by
  refine ⟨by decide, ?_⟩
  unfold intent at *
  grind

end Talmud.InevitableEffect
