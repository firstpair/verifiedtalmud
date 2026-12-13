import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 48b:12-15. The first resolution distinguishes Yose’s permission for material headed for loss from his restriction where material remains.
MODEL: In the two disputed cases compare a blanket joint-cause restriction with one conditioned on persistence. Hold all other grounds constant.
-/
namespace Talmud.DispersalCausationReply
open Catalog

def test (v : Person) (blanket contributes disperses : Prop) := v=«rabbi-yose-b-chalafta» ∧ contributes ∧ (blanket ∨ ¬disperses)

theorem criterion (c d : Prop) :
    test «rabbi-yose-b-chalafta» True c d ∧ ¬test «rabbi-yose-b-chalafta» False c d ↔ c ∧ d := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) :
    (test «rabbi-yose-b-chalafta» False c False ↔ test «rabbi-yose-b-chalafta» False c True) ↔ ¬c := by
  simp [test] at * <;> grind

end Talmud.DispersalCausationReply
