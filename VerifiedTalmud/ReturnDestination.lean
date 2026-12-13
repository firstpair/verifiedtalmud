import VerifiedTalmud.Catalog

namespace Talmud.ReturnDestination
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 7:7:1–2.
MODELING: Compare the two proposed reference points for a return within thirty days. Model positive day indices. Leave Acre’s boundary status open. -/

def timely (p : Person) (home : Nat) (place : Nat) :=
 (p=«rabbi-elazar-b-pedat» ∧ (home≤30)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (place≤30))

theorem contrast (home : Nat) (place : Nat) : timely «rabbi-elazar-b-pedat» home place ∧ ¬timely «rabbi-yochanan-b-napacha» home place ↔ home≤30 ∧ 31≤place := by
  have ne : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold timely; grind

theorem intersection (home : Nat) (place : Nat) : place=home+1 → (timely «rabbi-elazar-b-pedat» home place ∧ ¬timely «rabbi-yochanan-b-napacha» home place ↔ home=30) := by
  have ne : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold timely; grind

end Talmud.ReturnDestination
