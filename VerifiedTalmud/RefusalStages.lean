import VerifiedTalmud.Catalog

namespace Talmud.RefusalStages
open Catalog
set_option autoImplicit false

def refuse (p : Person) (t h d : Nat) := p=«rabbi-meir» ∧ t<h ∨ p=«rabbi-yehudah-b-ilai» ∧ t<d

theorem interval (t h d : Nat) : (refuse «rabbi-yehudah-b-ilai» t h d ∧ ¬refuse «rabbi-meir» t h d) ↔ h≤t ∧ t<d := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold refuse at *
  grind

theorem coexist (t h d : Nat) (x : refuse «rabbi-meir» t h d) (y : h≤d) : refuse «rabbi-yehudah-b-ilai» t h d ∧ (¬ refuse «rabbi-yehudah-b-ilai» h h d ↔ h=d) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold refuse at *
  grind

end Talmud.RefusalStages
