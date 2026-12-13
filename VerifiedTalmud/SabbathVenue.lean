import VerifiedTalmud.Catalog

namespace Talmud.SabbathVenue
open Catalog
set_option autoImplicit false

/- Before destruction. First model the opposed implications raised
   as a question. Then isolate the extra venue condition. -/
def puzzle (a b : Person) (law temple province : Prop) :=
  a = «rabbi-yochanan-b-napacha» ∧ b = «rabbi-shimon-b-lakish» ∧
  (law → province) ∧ (¬law → ¬temple)

theorem exactly (t p : Prop) :
    (∃ l, puzzle «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» l t p)
      ↔ (t → p) := by
  constructor
  · rintro ⟨l,_,_,x,y⟩
    grind
  · exact fun h => ⟨t,rfl,rfl,h,fun no => no⟩

theorem impasse :
    ¬∃ l, puzzle «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» l True False := by
  rw [exactly]
  simp

def site (via : Person) (sabbath altar : Prop) :=
  via = «shimon-bar-yochai» ∧ (¬sabbath ∨ altar)

theorem location_matters (s : Prop) :
    site «shimon-bar-yochai» s True ∧ ¬site «shimon-bar-yochai» s False ↔ s := by
  simp [site]

end Talmud.SabbathVenue
