import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 83b:10-13. Rabbi Shimon ben Elazar’s objection is tested against levirate release and vow dissolution.
MODEL: An independent counterexample requires a different source of restriction and release without the original party’s own reconsideration. Rabbi Yohanan invokes regret for vows.
-/
namespace Talmud.DifferentReleaserObjection
open Catalog

def test (v w : Person) (d r : Prop) := v=«rabbi-shimon-b-elazar» ∧ w=«rabbi-yochanan-b-napacha» ∧ (d ∧ ¬r)

theorem criterion (d r : Prop) :
    ¬test «rabbi-shimon-b-elazar» «rabbi-yochanan-b-napacha» d r ∧ d ↔ d ∧ r := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d r : Prop) :
    ¬test «rabbi-shimon-b-elazar» «rabbi-yochanan-b-napacha» d r ∧ test «rabbi-shimon-b-elazar» «rabbi-yochanan-b-napacha» (¬d) r ↔ ¬d ∧ ¬r := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DifferentReleaserObjection
