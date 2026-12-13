import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 61b:12. Rabbi Yose restricts the directional prohibition to visibility, no fence and the period of the Divine Presence.
MODEL: Assume the relevant regional direction. Model the three restrictions jointly.
-/
namespace Talmud.VisibilityFenceConditions
open Catalog

def test (v : Person) (s f h : Prop) := v=«rabbi-yose-b-chalafta» ∧ (s ∧ ¬f ∧ h)

theorem criterion (s h : Prop) :
    test «rabbi-yose-b-chalafta» s False h ∧ ¬test «rabbi-yose-b-chalafta» s True h ↔ s ∧ h := by
  simp [test] at * <;> grind

theorem boundary (s f h : Prop) (q : ¬test «rabbi-yose-b-chalafta» s f h) :
    test «rabbi-yose-b-chalafta» True f h ∧ test «rabbi-yose-b-chalafta» s False h → False := by
  simp [test] at * <;> grind

end Talmud.VisibilityFenceConditions
