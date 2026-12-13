import VerifiedTalmud.Catalog

namespace Talmud.GebalitisHolding
open Catalog
set_option autoImplicit false

/-! SOURCE separate permission to consume from cultivation and tithe.
MODEL the proposed conclusions only, not every plot in the region. -/
def account (giver tenant : Person) (eat work exempt : Prop) :=
  giver = «antoninus1» ∧ tenant = «rabi» ∧ eat ∧ ¬work ∧ exempt

theorem constraints (e w t : Prop) :
    account «antoninus1» «rabi» e w t ↔
      ¬(e → w) ∧ ¬(t → w) := by
  simp [account]
  grind

theorem separate_grounds :
    (∃ e w t, ¬(e → w) ∧ ¬account «antoninus1» «rabi» e w t) ∧
    (∃ e w t, ¬(t → w) ∧ ¬account «antoninus1» «rabi» e w t) := by
  exact ⟨⟨True,False,False,by simp [account]⟩,⟨False,False,True,by simp [account]⟩⟩

theorem unique_profile (e w t : Prop) (h : account «antoninus1» «rabi» e w t) :
    ¬∃ allAllowed : Prop, (e ↔ allAllowed) ∧ (w ↔ allAllowed) ∧ (t ↔ allAllowed) := by
  unfold account at h
  grind

end Talmud.GebalitisHolding
