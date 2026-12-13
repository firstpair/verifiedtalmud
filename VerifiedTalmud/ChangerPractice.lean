import VerifiedTalmud.Catalog

namespace Talmud.ChangerPractice
open Catalog
set_option autoImplicit false

def regular (speaker : Person) (change paid : Prop) :=
  speaker = «rabbi-yehudah-b-ilai» ∧ (change → paid)

theorem denial (paid : Prop) :
    (∃ change : Prop, change ∧ regular «rabbi-yehudah-b-ilai» change paid) ↔ paid := by
  constructor
  · rintro ⟨c,h,_,a⟩
    exact a h
  · exact fun h => ⟨True,trivial,rfl,fun _ => h⟩

theorem asymmetry :
    (∃ change : Prop, regular «rabbi-yehudah-b-ilai» change True ∧ change) ∧
    (∃ change : Prop, regular «rabbi-yehudah-b-ilai» change True ∧ ¬change) := by
  exact ⟨⟨True,⟨rfl,id⟩,trivial⟩,⟨False,⟨rfl,fun _ => trivial⟩,id⟩⟩

end Talmud.ChangerPractice
