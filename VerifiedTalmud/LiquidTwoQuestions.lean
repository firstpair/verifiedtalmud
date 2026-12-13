import VerifiedTalmud.Catalog
/-! 16a:7. Separate the susceptibility of Temple slaughterhouse liquids from their capacity to convey impurity. -/
namespace Talmud.LiquidTwoQuestions
open Catalog

inductive Test where | themselves | others deriving DecidableEq
def impure (p : Person) (t : Test) := p = «shmuel-(amora)» ∧ t = .themselves
theorem split (t : Test) : (impure «shmuel-(amora)» t ∧ ¬ impure «rav» t) ↔ t = .themselves := by
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  simp [impure,h]
theorem agree (t : Test) : (impure «shmuel-(amora)» t ↔ impure «rav» t) ↔ t = .others := by
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  cases t <;> simp [impure,h]

end Talmud.LiquidTwoQuestions
