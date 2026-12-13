import VerifiedTalmud.Catalog

namespace Talmud.SpreadingSigns
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:8:4.
MODELING: Contrast stable signs after two weeks with complete spread during quarantine. Both retain signs at purification. The disputed obligation concerns birds only. The model uses Yohanan and Eleazar’s explicit opening positions. -/

def birds (p : Person) (spread : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ spread

theorem split (s : Prop) :
    (birds «rabbi-yochanan-b-napacha» s ∧ ¬birds «rabbi-elazar-b-pedat» s) ↔ s := by
  have ne : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [birds,ne]

theorem counterexample (p : Person) :
    ¬(∀ spread, birds p spread) := by
  intro h
  have x := h False
  simp [birds] at x

theorem sameSigns (p : Person) :
    (∃ answer : Prop, ∀ spread, answer ↔ birds p spread) ↔ p ≠ «rabbi-yochanan-b-napacha» := by
  constructor
  · rintro ⟨a,h⟩
    have x := h False
    have y := h True
    unfold birds at *
    grind
  · intro h
    exact ⟨False,by simp [birds,h]⟩

end Talmud.SpreadingSigns
