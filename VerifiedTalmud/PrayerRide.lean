import VerifiedTalmud.Catalog

namespace Talmud.PrayerRide
open Catalog
set_option autoImplicit false

/- The anonymous rule requires dismounting exactly with an available helper.
   Encode a rule by the occasions it requires dismounting. -/
def staysMounted (speaker : Person) (rule : Prop → Prop) :=
  speaker = «rabi» ∧ ∀ helper, ¬rule helper

theorem divergence (rule : Prop → Prop) (h : staysMounted «rabi» rule) (helper : Prop) :
    ¬(rule helper ↔ helper) ↔ helper := by
  simp [h.2 helper]

theorem needs_helper_test :
    ∃ f g : Prop → Prop, staysMounted «rabi» f ∧ (∀ x, g x ↔ x) ∧
    (f False ↔ g False) ∧ ¬(f True ↔ g True) := by
  exact ⟨fun _ => False,fun x => x,by simp [staysMounted]⟩

end Talmud.PrayerRide
