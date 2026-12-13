import VerifiedTalmud.Catalog

namespace Talmud.VowReferral
open Catalog
set_option autoImplicit false

def referral (judge first : Person) (direct middle last : Prop) :=
  judge = «rabbi-yose-b-chalafta» ∧ first = «rabbi-meir» ∧ (¬direct → ¬middle ∧ ¬last)

theorem backtrack (a b c : Prop) (h : referral «rabbi-yose-b-chalafta» «rabbi-meir» a b c) :
    b ∨ c → a := by
  unfold referral at h
  grind

theorem asymmetric :
    ∃ a b c : Prop, referral «rabbi-yose-b-chalafta» «rabbi-meir» a b c ∧ a ∧ ¬(b ∨ c) := by
  exact ⟨True,False,False,by simp [referral]⟩

end Talmud.VowReferral
