import VerifiedTalmud.Catalog

namespace Talmud.BirdLanguage
open Catalog
set_option autoImplicit false

def alias (p : Person) (d s h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (s ∧ (h ↔ ¬d))

theorem houses (d s h : Prop) (x : alias «rabbi-yochanan-b-napacha» d s h) : (d ↔ ¬(s ↔ h)) ∧ (h → s) := by
  unfold alias at *
  grind

theorem reclassify (d s h : Prop) (x : alias «rabbi-yochanan-b-napacha» d s h) : alias «rabbi-yochanan-b-napacha» (¬d) s (¬h) ∧ ¬alias «rabbi-yochanan-b-napacha» (¬d) (¬s) h := by
  unfold alias at *
  grind

end Talmud.BirdLanguage
