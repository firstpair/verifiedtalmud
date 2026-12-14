import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 51a:13-14. Rabbi Yishmael ben Elisha and Rabbi Yehoshua ben Levi report two shared counsels and different third cautions.
MODEL: Flags indicate observance of the cloak, washing, cup and procession cautions. Compare conformity to the reported lists in their narrative setting.
-/
namespace Talmud.OverlappingThreeCounsels
open Catalog

def test (v : Person) (c h u p : Prop) := c ∧ h ∧ (v=«rabbi-yishmael-b-elisha» ∧ u ∨ v=«rabbi-yehoshua-b-levi» ∧ p)

theorem criterion (c h u p : Prop) :
    ¬(test «rabbi-yishmael-b-elisha» c h u p ↔ test «rabbi-yehoshua-b-levi» c h u p) ↔ c ∧ h ∧ ¬(u ↔ p) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (c h u p : Prop) (q : test «rabbi-yishmael-b-elisha» c h u p) :
    test «rabbi-yehoshua-b-levi» c h u p ↔ p := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.OverlappingThreeCounsels
