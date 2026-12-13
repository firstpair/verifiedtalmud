import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 9:1:4. Rabbi Yose the Galilean objects to divided marital status. Rabbi Akiva tests the exception with a priest and his fellow priests after the husband’s death.
MODEL: Let permission be tested for the excepted priest and an ordinary peer. Compare uniform treatment with the proposed asymmetry of widowhood and divorce. This is an objection, not a judgment of validity.
-/
namespace Talmud.ExceptionalPriestStatus
open Catalog

def test (v : Person) (excepted peer : Prop) := v=«rabbi-yose-hagelili» ∧ (excepted ↔ peer) ∨ v=«rabbi-akiva» ∧ excepted ∧ ¬peer

theorem criterion (e p : Prop) (k : test «rabbi-akiva» e p) :
    ¬test «rabbi-yose-hagelili» e p ∧ ¬test «rabbi-akiva» p e := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

theorem boundary (e p : Prop) :
    ¬test «rabbi-yose-hagelili» e p ↔ test «rabbi-akiva» e p ∨ test «rabbi-akiva» p e := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

end Talmud.ExceptionalPriestStatus
