import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 129a:8-9. Rava narrows the thirty-day interval attributed to Shmuel as understood in Nehardea.
MODEL: Model the historical scope of the restriction in elapsed days alone without any health recommendation.
-/
namespace Talmud.ThirtyDayQualification
open Catalog

def test (v : Person) (p : Prop) (d : Nat) := (v=«shmuel-(amora)» ∧ d<30) ∨ (v=«rava» ∧ d<30 ∧ ¬p)

theorem criterion (p : Prop) (d : Nat) :
    test «shmuel-(amora)» p d ∧ ¬test «rava» p d ↔ p ∧ d<30 := by
  simp [test,«shmuel-(amora)»,«rava»] at * <;> grind

theorem boundary (p : Prop) (d k : Nat) (_h : test «rava» p d) :
    ¬test «shmuel-(amora)» p (d+k) ↔ 30-d≤k := by
  simp [test,«shmuel-(amora)»,«rava»] at * <;> grind

end Talmud.ThirtyDayQualification
