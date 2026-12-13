import VerifiedTalmud.Catalog

namespace Talmud.MarriagePresumptions
open Catalog
set_option autoImplicit false

def readings (p : Person) (m e h : Prop) := p=«rav» ∧ (e ∧ (h ↔ m))

theorem earnings (m e h : Prop) (x : readings «rav» m e h) : (e ∧ ¬h ↔ ¬m) ∧ (h → e) := by
  unfold readings at *
  grind

theorem contrast (m e h : Prop) (x : readings «rav» m e h) : readings «rav» (¬m) e (¬h) ∧ ¬readings «rav» (¬m) e h := by
  unfold readings at *
  grind

end Talmud.MarriagePresumptions
