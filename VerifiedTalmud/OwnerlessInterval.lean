import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 43a:7-8. Rabbi Yoḥanan explains Rabbi Yose by acquisition at receipt. Rabbi Abba raises the prior-vow qualification.
MODEL: Compare vow times preceding receipt with those preceding renunciation, leaving the objection open.
-/
namespace Talmud.OwnerlessInterval
open Catalog

def test (v : Person) (authority : Person) (vow receipt : Nat) := v=«rabbi-yochanan-b-napacha» ∧ authority=«rabbi-yose-b-chalafta» ∧ vow<receipt

theorem gap (v d r : Nat) :
    (test «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» v r ∧ ¬(v<d)) ↔ d≤v ∧ v<r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-b-chalafta»] at * <;> omega

theorem witness (d r : Nat) :
    (∃ t, test «rabbi-yochanan-b-napacha» «rabbi-yose-b-chalafta» t r ∧ d≤t) ↔ d<r := by
  constructor
  · rintro ⟨t,h,k⟩; simp [test] at h; omega
  · intro h; exact ⟨d,by simp [test,h]⟩

end Talmud.OwnerlessInterval
