import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:1:1-2. The text attributes four priestly blessings to Rabbi Meir and infers the corresponding prayers.
MODEL: In the listed setting each lifting occurs during a distinct daytime prayer. Let p be prayers, u those without lifting, and n night prayers, a subset of the unmatched.
-/
namespace Talmud.FastDayPrayerBound
open Catalog

def test (v : Person) (p u n : Nat) := v=«rabbi-meir» ∧ (p=4+u ∧ n≤u)

theorem criterion (p u n : Nat) (q : test «rabbi-meir» p u n) :
    4≤p-n ∧ (p=4 → n=0 ∧ u=0) := by
  simp [test] at * <;> grind

theorem boundary (p u n x : Nat) (q : test «rabbi-meir» p u n) :
    test «rabbi-meir» (p+x) (u+x) (n+x) ∧ p-n=(p+x)-(n+x) := by
  simp [test] at * <;> grind

end Talmud.FastDayPrayerBound
