import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:5:1. Rabbi Shimon accepts other kinds at the edge and Rabbi Yose permits a test row of flax even in the interior.
MODEL: Within a wheat field beside wheat compare positive permissions for one row. Silence is not prohibition.
-/
namespace Talmud.TrialFlaxExceptions
open Catalog

def test (v : Person) (e f t : Prop) := v=«shimon-bar-yochai» ∧ e ∨ v=«rabbi-yose-b-chalafta» ∧ f ∧ (e ∨ t)

theorem criterion (e f t : Prop) :
    test «shimon-bar-yochai» e f t ∧ ¬test «rabbi-yose-b-chalafta» e f t ↔ e ∧ ¬f := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (e f t : Prop) :
    test «rabbi-yose-b-chalafta» e f t ∧ ¬test «shimon-bar-yochai» e f t ↔ ¬e ∧ f ∧ t := by
  simp [test,«shimon-bar-yochai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.TrialFlaxExceptions
