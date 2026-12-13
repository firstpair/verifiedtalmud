import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 86b:7-10. Rav counts three calves. Rav Ḥanan bar Rava explains the choice by three individual portions.
MODEL: Each calf supplies one of the specified portions. Compare repeated three-guest services with a hypothetical one calf per service.
-/
namespace Talmud.ThreeGuestPortions
open Catalog

def test (v : Person) (services supply : Nat) := (v=«rav» ∧ supply=3*services) ∨ (v=«rav-hanan-b-rabbah» ∧ 3*services≤supply)

theorem criterion (g n : Nat) (h : test «rav» g n) :
    test «rav-hanan-b-rabbah» g n ∧ (test «rav-hanan-b-rabbah» g g ↔ g=0) := by
  simp [test,«rav»,«rav-hanan-b-rabbah»] at * <;> grind

theorem boundary (g n k : Nat) (h : test «rav» g n) :
    test «rav-hanan-b-rabbah» (g+k) (n+2*k) ↔ k=0 := by
  simp [test,«rav»,«rav-hanan-b-rabbah»] at * <;> grind

end Talmud.ThreeGuestPortions
