import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 76b:11-13. The festival offering of the fifteenth is excluded because later days are available and the Sabbath is not displaced.
MODEL: Formalize the stated implications from makeup availability to lack of Sabbath override and from there to lack of impurity override. Do not assert converses.
-/
namespace Talmud.FestivalMakeupChain
open Catalog

def test (m s i : Prop) := (m → ¬s) ∧ (¬s → ¬i)

theorem criterion (m s i : Prop) (h : test m s i) (q : i) :
    s ∧ ¬m := by
  simp [test] at * <;> grind

theorem boundary (m s i : Prop) (h : test m s i) (q : m) :
    ¬i ∧ test False s i ∧ ¬test m True i := by
  simp [test] at * <;> grind

end Talmud.FestivalMakeupChain
