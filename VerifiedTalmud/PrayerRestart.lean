import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 5:3:4. Hananiah ben Gamliel on the first three. Ada bar bar Hana and Geniva transmit Rav's last-three rule. Compare 5:3:1 for the ordinary restart.
MODEL: Number the blessings from one. Assume at least six, so the two groups are disjoint, and identify Service as the first of the closing three.
-/
namespace Talmud.PrayerRestart
open Catalog

def restart (report : Person) (n i : Nat) :=
  if report = «rabbi-hananiah-b-gamaliel» ∧ i ≤ 3 then 1
  else if report = «ada-b-bar-hana» ∧ n < i+3 then n-2 else i

theorem withinTwo (v : Person) (n i : Nat) (h : 6 ≤ n) (p : 1 ≤ i) (q : i ≤ n) :
    restart v n i ≤ i ∧ i ≤ restart v n i + 2 := by
  unfold restart
  split <;> try split
  all_goals omega

theorem differs (i n : Nat) (h : 6 ≤ n) (p : 1 ≤ i) (q : i ≤ n) :
    (restart «rabbi-hananiah-b-gamaliel» n i ≠ i ∨ restart «ada-b-bar-hana» n i ≠ i)
      ↔ (i = 2 ∨ i = 3 ∨ i+1 = n ∨ i = n) := by
  simp [restart, «rabbi-hananiah-b-gamaliel», «ada-b-bar-hana»]
  omega

theorem stable (n i : Nat) :
    restart «ada-b-bar-hana» n (restart «ada-b-bar-hana» n i) = restart «ada-b-bar-hana» n i := by
  simp [restart, «rabbi-hananiah-b-gamaliel», «ada-b-bar-hana»]
  grind

end Talmud.PrayerRestart
