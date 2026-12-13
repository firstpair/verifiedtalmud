import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 100a:16-20. Eliezer and Yehoshua select four or one for the mixed requirement. They contest whether addition and omission apply in a mixture.
MODEL: Compare numerical excess and shortfall only. No inference that either prohibition actually applies to a mixture.
-/
namespace Talmud.MixtureCounts
open Catalog

def prescribed (v : Person) :=
  if v=«rabbi-eliezer-b-hyrcanus» then 4 else 1

theorem tradeoff (n : Nat) (h : prescribed «rabbi-yehoshua-b-hananyah»≤n) (k : n≤prescribed «rabbi-eliezer-b-hyrcanus») :
    n-prescribed «rabbi-yehoshua-b-hananyah»+(prescribed «rabbi-eliezer-b-hyrcanus»-n)=3 := by
  simp [prescribed,«rabbi-yehoshua-b-hananyah»,«rabbi-eliezer-b-hyrcanus»] at *; omega

theorem middle (n : Nat) :
    n-prescribed «rabbi-yehoshua-b-hananyah» ≠ prescribed «rabbi-eliezer-b-hyrcanus»-n := by
  simp [prescribed,«rabbi-yehoshua-b-hananyah»,«rabbi-eliezer-b-hyrcanus»]; omega

end Talmud.MixtureCounts
