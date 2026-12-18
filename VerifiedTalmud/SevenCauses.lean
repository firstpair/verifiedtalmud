import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SevenCauses
open Catalog
set_option autoImplicit false

def triggers (p : Person) (a b c d e f g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g)

def attribution5 : List String := ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יוחנן", "על", "שבעה", "דברים", "נגעים", "באין", "על", "לשון", "הרע", "ועל", "שפיכות", "דמים", "ועל", "שבועת", "שוא", "ועל", "גילוי", "עריות", "ועל", "גסות", "הרוח", "ועל", "הגזל", "ועל", "צרות", "העין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution5.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem remaining (a b c d e f g : Prop) (h : triggers «rabbi-yochanan-b-napacha» a b c d e f g) (k : ¬a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e) : (participant «rabbi-shmuel-b-nahmani» = true) ∧
    ((¬f → g) ∧ (¬g → f)) := by
  refine ⟨by decide, ?_⟩
  unfold triggers at *
  grind

theorem single (a b c d e f g : Prop) (h : triggers «rabbi-yochanan-b-napacha» a b c d e f g) : (participant «rabbi-shmuel-b-nahmani» = true) ∧
    (¬triggers «rabbi-yochanan-b-napacha» False b c d e f g ↔ a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e ∧ ¬f ∧ ¬g) := by
  refine ⟨by decide, ?_⟩
  unfold triggers at *
  grind

end Talmud.SevenCauses
