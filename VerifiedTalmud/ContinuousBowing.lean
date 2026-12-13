import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 34b:1-2. In the direct report from Yehoshua ben Levi a king stays bowed, unlike the sequence of separate bows in the preceding report.
MODEL: Compare distinct entries into a bow across n blessings, not duration. Model the continuous bow as one entry for any positive length.
-/
namespace Talmud.ContinuousBowing
open Catalog

def entries (v : Option Person) (n : Nat) :=
  if v=some «rabbi-yehoshua-b-levi» then min n 1 else 2*n

theorem saving (n : Nat) (h : 0<n) :
    entries none n - entries (some «rabbi-yehoshua-b-levi») n = 2*(n-1)+1 := by
  simp [entries]; omega

theorem append (n m : Nat) :
    entries (some «rabbi-yehoshua-b-levi») (n+m) < entries (some «rabbi-yehoshua-b-levi») n + entries (some «rabbi-yehoshua-b-levi») m ↔ 0<n ∧ 0<m := by
  simp [entries]; omega

end Talmud.ContinuousBowing
