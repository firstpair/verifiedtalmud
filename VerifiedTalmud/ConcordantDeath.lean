import VerifiedTalmud.Catalog

namespace Talmud.ConcordantDeath
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:5:1.
MODELING: Focus on co-wives both reporting death. Model the distinction between exact agreement and agreement on death under differing descriptions. This concerns the objection to remarriage alone. -/

inductive Report where | natural | killed | alive deriving DecidableEq
def accepted (p : Person) (a b : Report) :=
  a ≠ .alive ∧ b ≠ .alive ∧ (a=b ∨ p=«rabbi-yehudah-b-ilai» ∨ p=«shimon-bar-yochai»)

theorem split (x y : Report) :
    (accepted «rabbi-yehudah-b-ilai» x y ∧ ¬accepted «rabbi-meir» x y) ↔
    (x=.natural ∧ y=.killed) ∨ (x=.killed ∧ y=.natural) := by
  unfold accepted
  cases x <;> cases y <;> decide

theorem symmetric (p : Person) (x y : Report) :
    accepted p x y ↔ accepted p y x := by
  unfold accepted
  grind

theorem lostDetail :
    ¬∃ f : Prop → Prop → Prop, ∀ a b : Report,
      f (a ≠ .alive) (b ≠ .alive) ↔ accepted «rabbi-meir» a b := by
  rintro ⟨f,h⟩
  have x := h .natural .natural
  have y := h .natural .killed
  have j : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  have s : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  simp [accepted,j,s] at x y
  contradiction

end Talmud.ConcordantDeath
