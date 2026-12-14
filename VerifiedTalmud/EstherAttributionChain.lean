import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 15a:20. Esther’s report in Mordecai’s name illustrates attribution as a sufficient ground for redemption.
MODEL: Distinguish reporting from naming the source. Test the maxim as a one-way implication in this example, with no claim that the stated route is necessary.
-/
namespace Talmud.EstherAttributionChain
open Catalog

def test (v w : Person) (r n q : Prop) := v=«esther» ∧ w=«mordekhai» ∧ (r ∧ n → q)

theorem criterion (r n q : Prop) (h : test «esther» «mordekhai» r n q) (k : ¬q) :
    ¬(r ∧ n) ∧ (r → ¬n) := by
  simp [test,«esther»,«mordekhai»] at * <;> grind

theorem boundary (r n q : Prop) (h : test «esther» «mordekhai» r n q) :
    test «esther» «mordekhai» r n (¬q) ↔ ¬r ∨ ¬n := by
  simp [test,«esther»,«mordekhai»] at * <;> grind

end Talmud.EstherAttributionChain
