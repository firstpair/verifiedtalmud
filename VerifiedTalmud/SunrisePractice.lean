import VerifiedTalmud.Catalog

namespace Talmud.SunrisePractice
open Catalog

/- SOURCE: Berakhot 25b:2–3.
MODELING: Rabbi Eliezer's sunrise deadline and the practice Rabbi Yohanan reports of finishing exactly at sunrise. Test compatibility with a later deadline without setting its value. -/

def deadline (p : Person) (finish : Nat) (sunrise : Nat) := p=Person.eliezer ∧ finish≤sunrise

def practice (p : Person) (finish : Nat) (sunrise : Nat) := p=«rabbi-yochanan-b-napacha» ∧ finish=sunrise

def shared (finish : Nat) (outerLimit : Nat) := finish≤outerLimit

theorem nonidentification (finish : Nat) (sunrise : Nat) (outerLimit : Nat) : sunrise<outerLimit → practice «rabbi-yochanan-b-napacha» finish sunrise → deadline Person.eliezer finish sunrise ∧ shared finish outerLimit := by
  unfold deadline practice shared at *
  grind

theorem discriminatingObservation (finish : Nat) (sunrise : Nat) (outerLimit : Nat) : sunrise≤outerLimit → (¬(deadline Person.eliezer finish sunrise ↔ shared finish outerLimit) ↔ sunrise<finish ∧ finish≤outerLimit) := by
  unfold deadline shared at *
  grind

end Talmud.SunrisePractice
