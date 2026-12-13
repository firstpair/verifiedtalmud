import VerifiedTalmud.Catalog

namespace Talmud.UncertainTeruma
open Catalog
set_option autoImplicit false

def together (p : Person) (a b : Nat) := (a=0 ∧ b=1) ∨ (p=«rabbi-yehoshua-b-hananyah» ∧ a=1 ∧ b=2)

theorem split (a b : Nat) : (together «rabbi-yehoshua-b-hananyah» a b ∧ ¬together «rabbi-eliezer-b-hyrcanus» a b) ↔ a=1 ∧ b=2 := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold together at *
  grind

theorem chain (a b c : Nat) (x : together «rabbi-yehoshua-b-hananyah» a b) (y : together «rabbi-yehoshua-b-hananyah» b c) : ¬together «rabbi-yehoshua-b-hananyah» a c ∧ together «rabbi-eliezer-b-hyrcanus» a b := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold together at *
  grind

end Talmud.UncertainTeruma
