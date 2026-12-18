import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WornProperty
open Catalog
set_option autoImplicit false

def awards (p : Person) (e s a u z : Prop) := p=«rav-pappa» ∧ ((s ∧ ¬u ∧ z) ∨ (¬s ∧ (u ↔ e ∨ a) ∧ (z ↔ e)))

def attribution9 : List String := ["ולא", "בלאות:", "א\"ל", "רב", "הונא", "בר", "חייא", "לרב", "כהנא", "אמרת", "לן", "משמיה", "דשמואל", "לא", "שנו", "אלא", "נכסי", "מלוג", "אבל", "נכסי", "צאן", "ברזל", "אית", "לה"]

def participant (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((attribution9.drop 3).take 4 = ["רב", "הונא", "בר", "חייא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution9.drop 7).take 2 = ["לרב", "כהנא"]) else
  if p = «shmuel-(amora)» then decide ((attribution9.drop 12).take 1 = ["דשמואל"]) else
  false

theorem identify (e s a : Prop) : (participant «rav-huna-b-chiya» = true ∧
     participant «rav-kahana-unspecified-bavli» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (awards «rav-pappa» e s a False True ↔ s) := by
  refine ⟨by decide, ?_⟩
  unfold awards at *
  grind

theorem reverse (e s a : Prop) : (participant «rav-huna-b-chiya» = true ∧
     participant «rav-kahana-unspecified-bavli» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (awards «rav-pappa» e s a True False ↔ ¬s ∧ ¬e ∧ a) := by
  refine ⟨by decide, ?_⟩
  unfold awards at *
  grind

end Talmud.WornProperty
