import VerifiedTalmud.Catalog

namespace Talmud.DayAnalogy
open Catalog
set_option autoImplicit false

def reading (speaker : Person) (returning relief : Prop) :=
  (speaker = «rabbi-akiva» ∧ ¬returning) ∨ (speaker = «rabbi-eliezer-b-hyrcanus» ∧ relief)

theorem coexistence (r l : Prop) :
    reading «rabbi-akiva» r l ∧ reading «rabbi-eliezer-b-hyrcanus» r l ↔ ¬r ∧ l := by
  simp [reading,show «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» by decide,show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» by decide]

theorem bridge (r l : Prop) (h : l → r) :
    ¬(reading «rabbi-akiva» r l ∧ reading «rabbi-eliezer-b-hyrcanus» r l) := by
  rw [coexistence]
  exact fun k => k.1 (h k.2)

end Talmud.DayAnalogy
