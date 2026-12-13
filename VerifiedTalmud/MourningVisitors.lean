import VerifiedTalmud.Catalog

namespace Talmud.MourningVisitors
open Catalog
set_option autoImplicit false

def keep (p : Person) (d : Nat) (v : Prop) := d≤7 ∧ (p=«rabbi-eliezer-b-hyrcanus» ∧ 2≤d ∧ ¬v ∨ p=«rabbi-yehoshua-b-hananyah» ∧ 3≤d)

theorem visitors (d : Nat) (v : Prop) : (keep «rabbi-yehoshua-b-hananyah» d v ∧ ¬keep «rabbi-eliezer-b-hyrcanus» d v) ↔ 3≤d ∧ d≤7 ∧ v := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold keep at *
  grind

theorem early (d : Nat) (v : Prop) : (keep «rabbi-eliezer-b-hyrcanus» d v ∧ ¬keep «rabbi-yehoshua-b-hananyah» d v) ↔ d=2 ∧ ¬v := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold keep at *
  grind

end Talmud.MourningVisitors
