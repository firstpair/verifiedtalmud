import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UpperProjection
open Catalog
set_option autoImplicit false

def reason (p : Person) (a b : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬a → b)

def attribution2 : List String := ["אמר", "רבא", "אמר", "רב", "נחמן", "אם", "תמצא", "לומר", "בית", "לאחד", "ודיוטא", "לאחד", "לא", "הוי", "שיור", "חוץ", "מדיוטא", "הוי", "שיור", "ואליבא", "דרב", "זביד", "דאמר", "שאם", "רצה", "להוציא", "בה", "זיזין", "מוציא"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution2.drop 1).take 1 = ["רבא"]) else
  if p = «rav-zevid» then decide ((attribution2.drop 20).take 2 = ["דרב", "זביד"]) else
  false

theorem undecided (a b : Prop) : (participant «rava» = true ∧
     participant «rav-zevid» = true) ∧
    (reason «rav-nachman-b-yaakov» a b ∧ reason «rav-nachman-b-yaakov» (¬a) b ↔ b) := by
  refine ⟨by decide, ?_⟩
  unfold reason at *
  grind

theorem limit (a b : Prop) (x : reason «rav-nachman-b-yaakov» a b) (y : ¬b) : (participant «rava» = true ∧
     participant «rav-zevid» = true) ∧
    (a ∧ ¬reason «rav-nachman-b-yaakov» (¬a) b) := by
  refine ⟨by decide, ?_⟩
  unfold reason at *
  grind

end Talmud.UpperProjection
