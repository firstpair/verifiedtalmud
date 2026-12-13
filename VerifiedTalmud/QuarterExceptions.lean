import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 38a:11. Eleazar’s ten quarter-log cases exclude disputed and abrogated rules. The water for the sota and the minimum for dilution illustrate an important difference.
MODEL: Compare whether a given amount meets each minimum, measured in subdivisions of a quarter.
-/
namespace Talmud.QuarterExceptions
open Catalog

def enough (v : Person) (u n : Nat) :=
  (v=«rabbi-yehudah-b-ilai» ∨ v=«rabbi-zakkai») ∧ u≤n

theorem opposite (u n : Nat) :
    (enough «rabbi-yehudah-b-ilai» u n ∧ n<2*u) ∧
      (0<n ∧ ¬enough «rabbi-zakkai» u n) ↔ False := by
  simp [enough] <;> omega

theorem partitionBand (u n : Nat) (h : 0<u) :
    ((enough «rabbi-yehudah-b-ilai» u n ∧ n<2*u) ∨
      (0<n ∧ ¬enough «rabbi-zakkai» u n)) ↔ 0<n ∧ n<2*u := by
  simp [enough]; omega

end Talmud.QuarterExceptions
