import VerifiedTalmud.Catalog

namespace Talmud.DaysOrYears
open Catalog
set_option autoImplicit false

/- Abstract predicates, without turning "many days" into a
   prescribed number of days or asserting a lifespan. -/
def reply (speaker : Person) (days years blessing : Prop) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ days ∧ (blessing → years)

theorem elders (b : Prop) :
    reply «rabbi-yochanan-b-napacha» True False b ↔ ¬b := by
  simp [reply]

theorem implication_needed (d y : Prop) (h : reply «rabbi-yochanan-b-napacha» d y False) :
    (d → y) ↔ y := by
  exact ⟨fun f => f h.2.1,fun v _ => v⟩

theorem contextual (d y : Prop) (h : reply «rabbi-yochanan-b-napacha» d y False)
    (short : ¬y) :
    (∃ years, reply «rabbi-yochanan-b-napacha» d years True) ∧
    ¬∃ years, (years ↔ y) ∧ reply «rabbi-yochanan-b-napacha» d years True := by
  constructor
  · exact ⟨True,rfl,h.2.1,fun _ => trivial⟩
  · rintro ⟨_,eq,a⟩
    exact short (eq.mp (a.2.2 trivial))

end Talmud.DaysOrYears
