import VerifiedTalmud.Catalog

namespace Talmud.WitnessSession
open Catalog
set_option autoImplicit false

def openWindow (p : Person) (t s d : Nat) := p=«rabbah-b-nachmani» ∧ t<s ∨ p=«rav-yosef-b-chiyya» ∧ t<d

theorem gap (t s d : Nat) : (openWindow «rabbah-b-nachmani» t s d ∧ ¬openWindow «rav-yosef-b-chiyya» t s d) ↔ d≤t ∧ t<s := by
  have distinct : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  unfold openWindow at *
  grind

theorem existence (s d : Nat) : (∃ t, openWindow «rabbah-b-nachmani» t s d ∧ ¬openWindow «rav-yosef-b-chiyya» t s d) ↔ d<s := by
  simp only [gap]
  constructor
  · rintro ⟨t,x,y⟩
    omega
  · exact fun h => ⟨d,by omega,h⟩

end Talmud.WitnessSession
