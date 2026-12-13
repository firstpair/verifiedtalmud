import VerifiedTalmud.Catalog

namespace Talmud.FrankincenseContexts
open Catalog
set_option autoImplicit false

def measure (p : Person) (b : Prop) (s e : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (e=s ∧ ((b ∧ s=2) ∨ (¬b ∧ s=1)))

theorem finalCount (b : Prop) (s e : Nat) (h : measure «rabbi-yochanan-b-napacha» b s e) : (b ↔ e=2) ∧ (¬b ↔ e=1) := by
  unfold measure at *
  grind

theorem noLoss (b : Prop) (s e d : Nat) (h : measure «rabbi-yochanan-b-napacha» b s e) (x : d>0) : ¬measure «rabbi-yochanan-b-napacha» b s (e-d) ∧ ¬measure «rabbi-yochanan-b-napacha» (¬b) s (e-d) := by
  unfold measure at *
  grind

end Talmud.FrankincenseContexts
