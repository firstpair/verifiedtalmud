import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 28b:6-7. Rabbi Meir’s account of the tahash leaves wild versus domestic undecided, with a wild counterexample to the horn inference.
MODEL: Encode the accepted purity inference and test whether a further inference to domestic status follows. The one-horn premise is fixed and the additional rule is hypothetical.
-/
namespace Talmud.SingleHornUnderdetermination
open Catalog

def test (v : Person) (p d r : Prop) := v=«rabbi-meir» ∧ (p ∧ (r → d))

theorem criterion (p r : Prop) :
    test «rabbi-meir» p True r ∧ test «rabbi-meir» p False r ↔ p ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (p d r : Prop) (q : test «rabbi-meir» p d r) (h : ¬d) :
    ¬r ∧ test «rabbi-meir» p True False := by
  simp [test] at * <;> grind

end Talmud.SingleHornUnderdetermination
