import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 83a:5. Rabbi Tarfon’s objection constructs a later levirate obstacle from an excluded husband.
MODEL: Track the exclusion remaining operative, marriage to that man’s brother and death without children. Treat this as a possible counterexample, not proof that every restriction has this outcome.
-/
namespace Talmud.ExcludedMarriageObstacle
open Catalog

def test (v : Person) (e b d : Prop) := v=«rabbi-tarfon» ∧ (e ∧ b ∧ d)

theorem criterion (e b d : Prop) :
    ¬test «rabbi-tarfon» e b d ∧ test «rabbi-tarfon» e b True ↔ e ∧ b ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (e b d : Prop) (q : test «rabbi-tarfon» e b d) :
    ¬test «rabbi-tarfon» False b d ∧ ¬test «rabbi-tarfon» e False d ∧ d := by
  simp [test] at * <;> grind

end Talmud.ExcludedMarriageObstacle
