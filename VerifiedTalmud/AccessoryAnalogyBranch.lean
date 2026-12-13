import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 52a:16-18. The proposed analysis of accessories narrows the live question to Rabbi Yishmael’s immediate prohibition for an Israelite’s object.
MODEL: Compare deriving status from other accessories with deriving it from the primary object, assuming the two shared cases require actual use. This framing is a proposal.
-/
namespace Talmud.AccessoryAnalogyBranch
open Catalog

def test (v : Person) (i j u : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (u ∨ i ∧ j) ∨ v=«rabbi-akiva» ∧ u

theorem criterion (i u : Prop) :
    test «rabbi-yishmael-b-elisha» i True u ∧ ¬test «rabbi-yishmael-b-elisha» i False u ↔ i ∧ ¬u := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (i j u : Prop) :
    test «rabbi-yishmael-b-elisha» i j u ∧ ¬test «rabbi-akiva» i j u ↔ i ∧ j ∧ ¬u := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.AccessoryAnalogyBranch
