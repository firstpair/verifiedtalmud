import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 125a:15. Rabbi Yose transmits testimony removing a handle requirement for an oven cover.
MODEL: Compare otherwise eligible items under the special cover reading and a hypothetical uniform handle condition. Keep the namesakes of the quoted authority unresolved.
-/
namespace Talmud.HandlelessOvenCover
open Catalog

def test (v : Person) (e c h : Prop) := v=«rabbi-yose-b-chalafta» ∧ (e ∧ (c ∨ h))

theorem criterion (e c h : Prop) :
    test «rabbi-yose-b-chalafta» e c h ∧ ¬test «rabbi-yose-b-chalafta» e False h ↔ e ∧ c ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (e c : Prop) :
    (test «rabbi-yose-b-chalafta» e c True ↔ test «rabbi-yose-b-chalafta» e c False) ↔ (e → c) := by
  simp [test] at * <;> grind

end Talmud.HandlelessOvenCover
