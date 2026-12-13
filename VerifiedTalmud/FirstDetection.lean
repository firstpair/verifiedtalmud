import VerifiedTalmud.Catalog
/-! 7a:11. TRANSMISSION Compare the initial lists of cases heard, without construing silence as rejection. -/
namespace Talmud.FirstDetection
open Catalog

inductive Case where | first | pregnant | nursing | elderly deriving DecidableEq
def reported (p : Person) (c : Case) := p = «rabbi-eliezer-b-hyrcanus» ∨ (p = «rabbi-yehoshua-b-hananyah» ∧ c = .first)

theorem intersection (c : Case) :
    (reported «rabbi-eliezer-b-hyrcanus» c ∧ reported «rabbi-yehoshua-b-hananyah» c) ↔ c = .first := by
  simp [reported,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]

theorem excess (c : Case) :
    (reported «rabbi-eliezer-b-hyrcanus» c ∧ ¬ reported «rabbi-yehoshua-b-hananyah» c) ↔ c = .pregnant ∨ c = .nursing ∨ c = .elderly := by
  cases c <;> simp [reported,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]

end Talmud.FirstDetection
