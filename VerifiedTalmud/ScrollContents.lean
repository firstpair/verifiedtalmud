import VerifiedTalmud.Catalog
/-! 17a:1–9. Restrict the comparison to the direct curse, the curse implied by the blessing, the instructions and the response. No position on the physical form of the scroll. -/
namespace Talmud.ScrollContents
open Catalog

inductive Part where | direct | implied | order | response deriving DecidableEq
open Part
def writes (who : Person) (x : Part) := who = «rabbi-yose-b-chalafta» ∨
  (who = «rabbi-meir» ∧ (x = direct ∨ x = implied)) ∨ (who = «rabbi-yehudah-b-ilai» ∧ x = direct)

theorem inclusions (x : Part) : (writes «rabbi-yehudah-b-ilai» x → writes «rabbi-meir» x) ∧ (writes «rabbi-meir» x → writes «rabbi-yose-b-chalafta» x) := by
  cases x <;> unfold writes <;> decide

theorem strict : (writes «rabbi-meir» implied ∧ ¬ writes «rabbi-yehudah-b-ilai» implied) ∧
    (writes «rabbi-yose-b-chalafta» response ∧ ¬ writes «rabbi-meir» response) := by
  unfold writes
  decide

theorem common (x : Part) : writes «rabbi-meir» x ∧ writes «rabbi-yehudah-b-ilai» x ∧ writes «rabbi-yose-b-chalafta» x ↔ x = direct := by
  cases x <;> unfold writes <;> decide

end Talmud.ScrollContents
