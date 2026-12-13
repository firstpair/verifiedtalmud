import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 23b:9-11. Rabbi Yoḥanan permits combining the values of the three grains to reach a peruta.
MODEL: Use integral subdivisions and consider the value threshold alone, leaving the general oath count unassigned.
-/
namespace Talmud.PerutaPooling
open Catalog

def test (v : Person) (unit wheat barley spelt : Nat) := v=«rabbi-yochanan-b-napacha» ∧ unit≤wheat+barley+spelt

theorem residual (u a b c : Nat) :
    test «rabbi-yochanan-b-napacha» u a b c ↔ u-(a+b)≤c := by
  simp [test] at * <;> omega

theorem essential (u a b c : Nat) (h : test «rabbi-yochanan-b-napacha» u a b c) (k : ¬test «rabbi-yochanan-b-napacha» u a b 0) :
    0<c ∧ a+b<u := by
  simp [test] at * <;> omega

end Talmud.PerutaPooling
