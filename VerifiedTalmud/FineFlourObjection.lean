import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 40a:10-13. Rava initially infers permission from refined bread while Rav Pappa questions the necessity of soaking.
MODEL: Formalize only the necessity premise and a proposed counterexample with genuine refinement and no soaking. The rural evidence depends on which flour the distinction includes.
-/
namespace Talmud.FineFlourObjection
open Catalog

def test (v : Person) (f s d : Prop) := v=«rava» ∧ (f → s) ∨ v=«rav-pappa» ∧ d ∧ f ∧ ¬s

theorem criterion (f s d : Prop) :
    test «rav-pappa» f s d ↔ d ∧ ¬test «rava» f s d := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

theorem boundary (f s d : Prop) (q : ¬s) (k : ¬test «rav-pappa» f s d) :
    ¬d ∨ ¬f ∧ test «rava» f s d := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

end Talmud.FineFlourObjection
