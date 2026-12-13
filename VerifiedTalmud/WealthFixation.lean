import VerifiedTalmud.Catalog

namespace Talmud.WealthFixation
open Catalog
set_option autoImplicit false

def fixation (p : Person) (a g c : Nat) (x y : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((x ↔ g≤a) ∧ (y ↔ c≤a))

theorem gap (a g c : Nat) (x y : Prop) (h : fixation «rabbi-yehudah-b-ilai» a g c x y) (o : g≤c) : (x ∧ ¬y ↔ g≤a ∧ a<c) ∧ (y → x) := by
  unfold fixation at *
  grind

theorem collapse (g c : Nat) (o : g≤c) : (fixation «rabbi-yehudah-b-ilai» g g c True True ↔ c=g) ∧ fixation «rabbi-yehudah-b-ilai» c g c True True := by
  unfold fixation at *
  grind

end Talmud.WealthFixation
