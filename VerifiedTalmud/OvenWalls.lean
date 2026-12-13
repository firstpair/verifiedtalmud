import VerifiedTalmud.Catalog
/-! 59b:1–4. Use a three-way classification of the walls. Treat the two reported distances of the carob as alternatives. -/
namespace Talmud.OvenWalls
open Catalog

inductive Position where | fallen | leaning | upright deriving DecidableEq
open Position
def respect (teacher : Person) (p : Position) :=
  (teacher = «rabbi-yehoshua-b-hananyah» ∧ p ≠ fallen) ∨ (teacher = «rabbi-eliezer-b-hyrcanus» ∧ p ≠ upright)

theorem stillLeaning (p : Position) : respect «rabbi-yehoshua-b-hananyah» p ∧ respect «rabbi-eliezer-b-hyrcanus» p ↔ p = leaning := by
  unfold respect
  cases p <;> decide

theorem independent :
    (∃ p, respect «rabbi-yehoshua-b-hananyah» p ∧ ¬ respect «rabbi-eliezer-b-hyrcanus» p) ∧ (∃ p, respect «rabbi-eliezer-b-hyrcanus» p ∧ ¬ respect «rabbi-yehoshua-b-hananyah» p) := by
  refine ⟨⟨upright,?_⟩,⟨fallen,?_⟩⟩ <;> unfold respect <;> decide

def distance (teacher : Person) (n : Nat) := teacher = «rabbi-eliezer-b-hyrcanus» ∧ (n = 100 ∨ n = 400)

theorem reports {m n : Nat} (a : distance «rabbi-eliezer-b-hyrcanus» m) (b : distance «rabbi-eliezer-b-hyrcanus» n) (h : m < n) :
    n = 4 * m ∧ n - m = 300 := by
  unfold distance at *
  omega

end Talmud.OvenWalls
