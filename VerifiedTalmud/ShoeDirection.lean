import VerifiedTalmud.Catalog

namespace Talmud.ShoeDirection
open Catalog
set_option autoImplicit false

def shoe (p : Person) (b r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((b ↔ ¬r))

theorem parallel (b r a c : Prop) (x : shoe «rabbi-yehudah-b-ilai» b r) (h : shoe «rabbi-yehudah-b-ilai» a c) (q : ¬(a ↔ b)) : (c ↔ b) ∧ (r ↔ a) := by
  unfold shoe at *
  grind

theorem unassigned (b r : Prop) (x : shoe «rabbi-yehudah-b-ilai» b r) : ∃ a c : Prop, shoe «rabbi-yehudah-b-ilai» a c ∧ ¬(a ↔ b) ∧ (c ↔ b) := by
  exact ⟨r,b,by unfold shoe at * <;> grind⟩

end Talmud.ShoeDirection
