import VerifiedTalmud.Catalog

namespace Talmud.OathBeforeScroll
open Catalog
set_option autoImplicit false

def survives (p : Person) (o w : Nat) := p=«rava» ∧ (o≤w)

theorem lateDrink (o w d : Nat) (a : w<o) (b : o≤d) : w<d ∧ ¬ survives «rava» o w ∧ survives «rava» o d := by
  unfold survives at *
  grind

theorem separate (w d : Nat) (a : w<d) : ∃ o, survives «rava» o d ∧ ¬ survives «rava» o w := by
  exact ⟨d,by unfold survives <;> grind⟩

end Talmud.OathBeforeScroll
