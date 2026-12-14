import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 107b:12. Rava cites Rav Sheshet’s hops comparison in explaining a second detachment case.
MODEL: Use a common sufficient rule of separation from the source of growth. Treat the botanical and animal examples as inputs. Bare liability does not identify its cause.
-/
namespace Talmud.GrowthSourceAnalogy
open Catalog

def test (v w : Person) (b p a l : Prop) := v=«rava» ∧ w=«rav-sheshet» ∧ ((b → a) ∧ (p → l))

theorem criterion (b p a l : Prop) (h : test «rava» «rav-sheshet» b p a l) (q : b ↔ p) (s : ¬l) :
    ¬b ∧ ¬p := by
  simp [test,«rava»,«rav-sheshet»] at * <;> grind

theorem boundary (b p a l : Prop) (h : test «rava» «rav-sheshet» b p a l) :
    test «rava» «rav-sheshet» b p (¬a) (¬l) ↔ ¬b ∧ ¬p := by
  simp [test,«rava»,«rav-sheshet»] at * <;> grind

end Talmud.GrowthSourceAnalogy
