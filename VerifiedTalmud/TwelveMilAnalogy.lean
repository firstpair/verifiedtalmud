import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 63b:6. Rabbi Yehuda reasons from the twelve mil journey to longer journeys to study.
MODEL: Formalize the distance component as a monotone benchmark, without assigning fixed distances between towns.
-/
namespace Talmud.TwelveMilAnalogy
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (12≤a+b)

theorem criterion (a b : Nat) :
    test «rabbi-yehudah-b-ilai» a b ↔ 12-a≤b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (h : test «rabbi-yehudah-b-ilai» a b) :
    6≤a ∨ 6≤b := by
  simp [test] at * <;> grind

end Talmud.TwelveMilAnalogy
