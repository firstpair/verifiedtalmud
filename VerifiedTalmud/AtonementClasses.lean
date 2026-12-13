import VerifiedTalmud.Catalog

namespace Talmud.AtonementClasses
open Catalog
set_option autoImplicit false

/- Classify the atonements under discussion by a broader heading. -/
def exchange (p : Person) (group : Nat → Nat) (a b : Nat) :=
  p = «shimon-bar-yochai» ∧ group a = group b

theorem chain (g : Nat → Nat) (x y z : Nat)
    (a : exchange «shimon-bar-yochai» g x y) (b : exchange «shimon-bar-yochai» g y z) :
    exchange «shimon-bar-yochai» g x z := ⟨rfl,a.2.trans b.2⟩

theorem exactness (g : Nat → Nat) :
    (∀ x y, exchange «shimon-bar-yochai» g x y → x = y) ↔
    ∀ x y, g x = g y → x = y := by simp [exchange]

theorem broader :
    ∃ g, exchange «shimon-bar-yochai» g 0 1 ∧ ¬exchange «shimon-bar-yochai» g 1 2 := by
  exact ⟨fun n => n/2,by simp [exchange]⟩

end Talmud.AtonementClasses
