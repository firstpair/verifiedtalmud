import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 1:1:14. Rabbi Yehuda recounts a Nazirite route to a desired offering. Rabbi Shimon calls those vows sinful.
MODEL: Compare access without a newly culpable act, considering only a preexisting occasion or the vow. The pious example lacks the former.
-/
namespace Talmud.PiousOfferingRoute
open Catalog

def test (v : Person) (occasion vow : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (occasion ∨ vow) ∨ v=«shimon-bar-yochai» ∧ occasion ∧ ¬vow

theorem criterion (o p : Prop) :
    test «rabbi-yehudah-b-ilai» o p ∧ ¬test «shimon-bar-yochai» o p ↔ p := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (o : Prop) :
    (∃ p : Prop, test «rabbi-yehudah-b-ilai» o p ∧ test «shimon-bar-yochai» o p) ↔ o := by
  constructor
  · rintro ⟨p,h,k⟩
    simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind
  · intro h
    exact ⟨False,by simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»,h]⟩

end Talmud.PiousOfferingRoute
