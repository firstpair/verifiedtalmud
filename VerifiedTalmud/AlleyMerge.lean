import VerifiedTalmud.Catalog

namespace Talmud.AlleyMerge
open Catalog
set_option autoImplicit false

def inside (p : Person) (l d : Nat) (u : Prop) := p=«rav» ∧ d≤l ∧ (u → d≤4)

theorem gap (l d : Nat) : (inside «rav» l d False ∧ ¬inside «rav» l d True) ↔ 4<d ∧ d≤l := by
  unfold inside at *
  grind

theorem equivalent (l : Nat) : (∀ d, inside «rav» l d False ↔ inside «rav» l d True) ↔ l≤4 := by
  constructor
  · intro x
    exact ((x l).mp ⟨rfl,by omega,by simp⟩).2.2 trivial
  · intro h d
    unfold inside
    grind

end Talmud.AlleyMerge
