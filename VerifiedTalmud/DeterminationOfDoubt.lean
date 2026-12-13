import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 2:1:5. The answer reconciles two statements of Reish Lakish by invoking the intervening guilt offering.
MODEL: Hold awareness of doubt fixed. Model the contrasting predictions d and e by the presence of a determining offering in each setting. This is a test of the proposed explanation only.
-/
namespace Talmud.DeterminationOfDoubt
open Catalog

def test (v : Person) (a b d e : Prop) := v=«rabbi-shimon-b-lakish» ∧ ((a ↔ d) ∧ (b ↔ e))

theorem criterion (a b : Prop) :
    test «rabbi-shimon-b-lakish» a b True False ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b d e : Prop) (q : test «rabbi-shimon-b-lakish» a b d e) :
    test «rabbi-shimon-b-lakish» a b e d ↔ (a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.DeterminationOfDoubt
