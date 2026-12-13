import VerifiedTalmud.Catalog

namespace Talmud.FemurDebate
open Catalog
set_option autoImplicit false

def guard (p : Person) (n b o : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<n ∧ 0<b ∧ b<o)

theorem dispute (n b o : Nat) (x : guard «rabbi-yochanan-b-napacha» n b o) : (¬(o≤n) ∧ b≤n) ↔ 0<n ∧ n<o ∧ ¬n<b := by
  unfold guard at *
  grind

theorem lower (b o : Nat) (x : guard «rabbi-yochanan-b-napacha» 1 b o) (y : 1<b) : guard «rabbi-yochanan-b-napacha» (b-1) b o ∧ b-1<o := by
  unfold guard at *
  grind

end Talmud.FemurDebate
