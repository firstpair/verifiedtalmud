import VerifiedTalmud.Catalog

namespace Talmud.PressedFigs
open Catalog
set_option autoImplicit false

def liftable (p : Person) (w m : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ 100≤w ∨ p=«rabbi-yehoshua-b-hananyah» ∧ 100≤m

theorem contrast (w m : Nat) (k : m≤w) : (¬(liftable «rabbi-eliezer-b-hyrcanus» w m ↔ liftable «rabbi-yehoshua-b-hananyah» w m)) ↔ m<100 ∧ 100≤w := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold liftable at *
  grind

theorem extra (w m d : Nat) (h : liftable «rabbi-eliezer-b-hyrcanus» w m) (k : ¬liftable «rabbi-yehoshua-b-hananyah» w m) : (liftable «rabbi-yehoshua-b-hananyah» (w+d) (m+d) ↔ 100-m≤d) ∧ ¬liftable «rabbi-yehoshua-b-hananyah» (w+d) m := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold liftable at *
  grind

end Talmud.PressedFigs
