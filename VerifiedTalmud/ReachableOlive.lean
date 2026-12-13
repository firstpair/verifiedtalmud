import VerifiedTalmud.Catalog

namespace Talmud.ReachableOlive
open Catalog
set_option autoImplicit false

/- Compare two sufficient tests rather than supplying their
   converses. Keep the two speakers distinct. -/
def answers (one two : Person) (near passed forgotten status : Prop) :=
  one = «rabbi-chiyya» ∧ two = «rabbi-yochanan-b-napacha» ∧
  (near → ¬status) ∧ (passed ∧ forgotten → status)

theorem conflict (r p f : Prop) :
    (¬∃ s, answers «rabbi-chiyya» «rabbi-yochanan-b-napacha» r p f s)
      ↔ r ∧ p ∧ f := by
  constructor
  · intro h
    have no : ¬(r → ¬(p ∧ f)) := fun neg => h ⟨p ∧ f,rfl,rfl,neg,id⟩
    grind
  · rintro ⟨hr,hp,hf⟩ ⟨s,_,_,x,y⟩
    exact x hr (y ⟨hp,hf⟩)

theorem undecided (r p f : Prop) :
    answers «rabbi-chiyya» «rabbi-yochanan-b-napacha» r p f True ∧
    answers «rabbi-chiyya» «rabbi-yochanan-b-napacha» r p f False ↔ ¬r ∧ ¬(p ∧ f) := by
  simp [answers]

end Talmud.ReachableOlive
