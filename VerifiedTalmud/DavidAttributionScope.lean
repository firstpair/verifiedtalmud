import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117a:8. Rabbi Meir reads the verse as attributing all praises in Psalms to David.
MODEL: Track recitation for two candidate praises independently of who first composed them, varying membership in the collection.
-/
namespace Talmud.DavidAttributionScope
open Catalog

def test (v w : Person) (a b x y : Prop) := v=«rabbi-meir» ∧ w=«king-david» ∧ ((a → x) ∧ (b → y))

theorem criterion (a b x y : Prop) (q : test «rabbi-meir» «king-david» a b x y) (k : ¬x) :
    ¬a ∧ test «rabbi-meir» «king-david» False b False y := by
  simp [test,«rabbi-meir»,«king-david»] at * <;> grind

theorem boundary (a b x y : Prop) :
    test «rabbi-meir» «king-david» a b x y ∧ test «rabbi-meir» «king-david» a b (¬x) (¬y) ↔ ¬a ∧ ¬b := by
  simp [test,«rabbi-meir»,«king-david»] at * <;> grind

end Talmud.DavidAttributionScope
