import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 68b:8-9. The objection to Rabbi Yehuda asks what distinguishes two inspections if a later sighting remains possible.
MODEL: Use discrete slots through the end of twilight. An inspection’s vulnerability to the objection is the existence of a later slot within the period, not a finding that a sighting occurred.
-/
namespace Talmud.TwilightInspectionGap
open Catalog

def test (v : Person) (e t : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (∃ k : Nat, e<k ∧ k≤t)

theorem criterion (e t : Nat) :
    test «rabbi-yehudah-b-ilai» e t ↔ e<t := by
  simp [test] <;> constructor
  · rintro ⟨k,h,q⟩
    omega
  · exact fun h => ⟨t,h,Nat.le_refl t⟩

theorem boundary (a b t : Nat) :
    test «rabbi-yehudah-b-ilai» a t ∧ ¬test «rabbi-yehudah-b-ilai» b t ↔ a<t ∧ t≤b := by
  rw [criterion,criterion] <;> omega

end Talmud.TwilightInspectionGap
