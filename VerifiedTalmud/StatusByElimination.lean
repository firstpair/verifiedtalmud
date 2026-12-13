import VerifiedTalmud.Catalog
/-! 11a:2. Compare the three readings of the expression in Leviticus. Partition the status question into enslaved, partly freed and free. The elimination argument is conditional on which cases are already accounted for. -/
namespace Talmud.StatusByElimination
open Catalog

inductive Status where | enslaved | partialFreedom | free deriving DecidableEq
open Status
def reading (who : Person) (x : Status) (covered : Status → Prop) :=
  (who = «rabbi-yehudah-b-ilai» ∧ x = partialFreedom) ∨ (who = «rabbi-yishmael-b-elisha» ∧ x = enslaved) ∨
  (who = «rabbi-eliezer-b-yaakov-(i)» ∧ ¬ covered x)

theorem agreement (f : Status → Prop) :
    (∀ x, reading «rabbi-yehudah-b-ilai» x f ↔ reading «rabbi-eliezer-b-yaakov-(i)» x f) ↔
      f enslaved ∧ ¬ f partialFreedom ∧ f free := by
  have a : «rabbi-yehudah-b-ilai» ≠ «rabbi-yishmael-b-elisha» := by decide
  have b : «rabbi-yehudah-b-ilai» ≠ «rabbi-eliezer-b-yaakov-(i)» := by decide
  have c : «rabbi-eliezer-b-yaakov-(i)» ≠ «rabbi-yishmael-b-elisha» := by decide
  simp [reading,a,b,c,Ne.symm b]
  constructor
  · intro h
    have u := h enslaved
    have v := h partialFreedom
    have w := h free
    grind
  · rintro ⟨u,v,w⟩ x
    cases x <;> simp [u,v,w]

theorem disagreement (f : Status → Prop) (x : Status) :
    ¬ (reading «rabbi-yehudah-b-ilai» x f ∧ reading «rabbi-yishmael-b-elisha» x f) := by
  have a : «rabbi-yehudah-b-ilai» ≠ «rabbi-yishmael-b-elisha» := by decide
  have b : «rabbi-yehudah-b-ilai» ≠ «rabbi-eliezer-b-yaakov-(i)» := by decide
  have c : «rabbi-yishmael-b-elisha» ≠ «rabbi-eliezer-b-yaakov-(i)» := by decide
  simp [reading,a,b,c,Ne.symm a]
  grind

end Talmud.StatusByElimination
