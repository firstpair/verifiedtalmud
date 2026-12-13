import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 154b:15-17. Abaye allows a view prohibiting direct side use while permitting indirect support. Rava links their prohibitions.
MODEL: Test compatibility constraints on permissions. Do not decide the later objections.
-/
namespace Talmud.SideSupports
open Catalog

def test (v : Person) (side indirect : Prop) := if v=«abaye» then ¬side else indirect → side

theorem overlap (s i : Prop) :
    (test «abaye» s i ∧ test «rava» s i) ↔ ¬s ∧ ¬i := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem difference (s i : Prop) :
    (test «abaye» s i ∧ ¬test «rava» s i) ↔ ¬s ∧ i := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.SideSupports
