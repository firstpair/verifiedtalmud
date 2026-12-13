import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:1:6. Half a log versus Akiva’s quarter. The Hebrew explicitly says wine, contrary to the English opening “oil”.
MODEL: Use a fixed number of units per quarter-log and count full portions.
-/
namespace Talmud.WineQuarters
open Catalog

def portions (v : Person) (n unit : Nat) :=
  n / (if v = «rabbi-akiva» then unit else 2*unit)

theorem range (u n : Nat) (h : 0<u) :
    (0 < portions «rabbi-akiva» n u ∧ n/(2*u)=0) ↔ u≤n ∧ n<2*u := by
  simp [portions, Nat.div_pos_iff, Nat.div_eq_zero_iff, h]; omega

theorem doubling (n : Nat) :
    portions «rabbi-akiva» n 1 = 2*(n/2) + n%2 := by
  simp [portions]; omega

end Talmud.WineQuarters
