import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 2:5:2. Huna locates the disputed finding by excluding the inward case. Johanan lists apparent doubts treated as certainties.
MODEL: distinguish evidential certainty from treatment. Use only the two locations discussed, excluding the boundary itself.
-/
namespace Talmud.DoubtTreatment
open Catalog

def location (v : Person) (inward sure : Prop) :=
  v = «rav-huna» ∧ (inward → sure)

def included (v : Person) (sure treated : Prop) :=
  v = «rabbi-yochanan-b-napacha» ∧ ¬sure ∧ treated

theorem possible (i t : Prop) :
    (∃ s, location «rav-huna» i s ∧ included «rabbi-yochanan-b-napacha» s t) ↔
      ¬i ∧ t := by
  constructor
  · rintro ⟨s,⟨_,h⟩,_,n,t'⟩
    exact ⟨fun a => n (h a),t'⟩
  · rintro ⟨n,h⟩
    exact ⟨False,⟨rfl,n⟩,rfl,id,h⟩

theorem dispositionAlone (i : Prop) :
    ∃ s, location «rav-huna» i s ∧ (s → True) ∧
      ¬included «rabbi-yochanan-b-napacha» s True := by
  exact ⟨True,by simp [location,included]⟩

end Talmud.DoubtTreatment
