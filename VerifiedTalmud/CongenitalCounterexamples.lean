import VerifiedTalmud.Catalog
/-! 7a:10–11. OBJECTION Test the proposed restriction against each of the two examples cited in reply. -/
namespace Talmud.CongenitalCounterexamples
open Catalog

inductive Defect where | acquired | extended | contracted deriving DecidableEq
def covered (p : Person) (d : Defect) := p = «rav-hiyya-b-yosef» ∨ (p = «rabbi-shimon-b-lakish» ∧ d = .acquired)

theorem objections (d : Defect) :
    (covered «rav-hiyya-b-yosef» d ∧ ¬ covered «rabbi-shimon-b-lakish» d) ↔ d = .extended ∨ d = .contracted := by
  cases d <;> simp [covered,show «rabbi-shimon-b-lakish» ≠ «rav-hiyya-b-yosef» by decide]

theorem common (d : Defect) :
    (covered «rabbi-shimon-b-lakish» d ↔ covered «rav-hiyya-b-yosef» d) ↔ d = .acquired := by
  simp [covered,show «rabbi-shimon-b-lakish» ≠ «rav-hiyya-b-yosef» by decide]

end Talmud.CongenitalCounterexamples
