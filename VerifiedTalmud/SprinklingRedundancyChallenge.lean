import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 10a:11-13. Rav Pappa’s alternative faces a redundancy reply invoking Rav Ashi’s inference.
MODEL: Test whether an explicit requirement must add information if the cross-rite conclusion is otherwise derivable. Keep this argument conditional on both derivability and nonredundancy.
-/
namespace Talmud.SprinklingRedundancyChallenge
open Catalog

def test (v w : Person) (d r p : Prop) := v=«rav-pappa» ∧ w=«rav-ashi» ∧ ((d ∧ p → ¬r))

theorem criterion (d r : Prop) :
    test «rav-pappa» «rav-ashi» d r False ∧ ¬test «rav-pappa» «rav-ashi» d r True ↔ d ∧ r := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

theorem boundary (d r : Prop) (q : ¬test «rav-pappa» «rav-ashi» d r True) :
    test «rav-pappa» «rav-ashi» False r True ∧ test «rav-pappa» «rav-ashi» d False True ∧ (d ↔ r) := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

end Talmud.SprinklingRedundancyChallenge
