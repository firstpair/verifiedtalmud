import VerifiedTalmud.Catalog

namespace Talmud.ExamEndpoints
open Catalog
set_option autoImplicit false

def credit (p : Person) (n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ n=7 ∨ p=«rabbi-yehoshua-b-hananyah» ∧ n=2 ∨ p=«rabbi-akiva» ∧ n=1

theorem finish (a b c : Nat) (x : credit «rabbi-eliezer-b-hyrcanus» a) (y : credit «rabbi-yehoshua-b-hananyah» b) (z : credit «rabbi-akiva» c) : a-b=5 ∧ a-c=6 ∧ b=c+1 := by
  unfold credit at *
  have d : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  have f : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  have g : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» := by decide
  grind

theorem between (n b c : Nat) (y : credit «rabbi-yehoshua-b-hananyah» b) (z : credit «rabbi-akiva» c) : (7≤b+n ∧ c+n<7 ↔ n=5) := by
  unfold credit at *
  have d : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  have f : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  have g : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» := by decide
  grind

end Talmud.ExamEndpoints
