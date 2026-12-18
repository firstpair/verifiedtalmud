import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DiscardedLimb
open Catalog
set_option autoImplicit false

def concern (p : Person) (w l v : Prop) := p=«rav-nachman-b-yaakov» ∧ (w ∧ l ∧ v)

def attribution10 : List String := ["מתקיף", "לה", "רב", "נחמן", "לשמואל", "יאמרו", "אבר", "ממנה", "מוטל", "באשפה", "ומותרת", "א\"ל", "רב", "אחא", "בר", "רב", "הונא", "לרב", "נחמן", "לרב", "נמי", "יאמרו", "אבר", "ממנה", "מוטל", "באשפה", "ומותרת"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((attribution10.drop 12).take 5 = ["רב", "אחא", "בר", "רב", "הונא"]) else
  if p = «shmuel-(amora)» then decide ((attribution10.drop 4).take 1 = ["לשמואל"]) else
  if p = «rav» then decide ((attribution10.drop 19).take 2 = ["לרב", "נמי"]) else
  false

theorem limit (w l : Prop) : (participant «rav-aha-b-rav-huna» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav» = true) ∧
    ((concern «rav-nachman-b-yaakov» w l True ∧ ¬ concern «rav-nachman-b-yaakov» w l False) ↔ w ∧ l) := by
  refine ⟨by decide, ?_⟩
  unfold concern at *
  grind

theorem broad (w l v : Prop) : (participant «rav-aha-b-rav-huna» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav» = true) ∧
    (((w ∧ l) ∧ ¬concern «rav-nachman-b-yaakov» w l v) ↔ w ∧ l ∧ ¬v) := by
  refine ⟨by decide, ?_⟩
  unfold concern at *
  grind

end Talmud.DiscardedLimb
