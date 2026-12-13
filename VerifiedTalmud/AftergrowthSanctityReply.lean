import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:3:5. Rabbi Shimon’s permission for aftergrowth coexists with Sabbatical sanctity.
MODEL: Separate permission from the continuing status and test an inference to unrestricted use.
-/
namespace Talmud.AftergrowthSanctityReply
open Catalog

def test (v : Person) (p s : Prop) := v=«shimon-bar-yochai» ∧ (p ∧ s)

theorem criterion (p s : Prop) (h : test «shimon-bar-yochai» p s) :
    ¬(p → ¬s) ∧ ¬(s → ¬p) := by
  simp [test] at * <;> grind

theorem boundary (p s u : Prop) (h : test «shimon-bar-yochai» p s) (k : s → ¬u) :
    ¬u ∧ ¬(p → u) := by
  simp [test] at * <;> grind

end Talmud.AftergrowthSanctityReply
