import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 67b:7. Rav Huna bar Ḥinnana's objection developed in :9 and Rava's answer in :10.
MODEL: Rock at least ten high and four wide. Scale area by a positive unit, distinguish cross-boundary prohibition and internal permission.
-/
namespace Talmud.SeaRock
open Catalog

def applies (v : Person) (crossing : Bool) (area unit : Nat) :=
  if v = «rav-huna-b-chinana» then crossing ∧ area ≤ 2*unit
  else v = «rava» ∧ ((crossing = true) ∨ area ≤ 2*unit)

theorem conflict (a u : Nat) :
    applies «rava» true a u ∧ ¬ applies «rav-huna-b-chinana» true a u ↔ 2*u < a := by
  simp [applies, «rav-huna-b-chinana», «rava»]

theorem transitionPoint (a u : Nat) :
    applies «rava» false a u ∧ ¬ applies «rava» false (a+1) u ↔ a = 2*u := by
  simp [applies, «rav-huna-b-chinana», «rava»]; omega

end Talmud.SeaRock
