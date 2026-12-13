import VerifiedTalmud.Catalog
/-! 5a:1–5. ARGUMENT Compare the intermediate reading proposed by Rabbi Zeira with the consumption reading. Use stages 0 before readiness, 1 ready, 2 applied. Other prerequisites are held fixed. -/
namespace Talmud.OvernightFitness
open Catalog

def threshold (s : Person) := if s = «rav-zera» then 1 else 2
def attained (s : Person) (stage : Nat) := threshold s ≤ stage

theorem gap (n : Nat) : (attained «rav-zera» n ∧ ¬ attained «rabbi-yochanan-b-napacha» n) ↔ n = 1 := by
  have e : «rabbi-yochanan-b-napacha» ≠ «rav-zera» := by decide
  simp [attained,threshold,e]
  omega

theorem ambiguity (stage : Nat) (h : stage = 1 ∨ stage = 2) :
    (attained «rav-zera» stage ↔ attained «rabbi-yochanan-b-napacha» stage) ↔ stage = 2 := by
  have e : «rabbi-yochanan-b-napacha» ≠ «rav-zera» := by decide
  simp [attained,threshold,e]
  omega

end Talmud.OvernightFitness
