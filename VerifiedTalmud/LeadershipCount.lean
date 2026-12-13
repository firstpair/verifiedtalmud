import VerifiedTalmud.Catalog

namespace Talmud.LeadershipCount
open Catalog
set_option autoImplicit false

def answers (p : Person) (w h t a : Prop) := p=«rabbi-yonatan» ∧ ((t ↔ ¬w) ∧ (a ↔ ¬h))

theorem agreement (w h t a : Prop) (x : answers «rabbi-yonatan» w h t a) : ((t ↔ a) ↔ (w ↔ h)) := by
  unfold answers at *
  grind

theorem separation (w h t a : Prop) (x : answers «rabbi-yonatan» w h t a) : (t ∧ ¬a ↔ ¬w ∧ h) ∧ (¬t ∧ a ↔ w ∧ ¬h) := by
  unfold answers at *
  grind

end Talmud.LeadershipCount
