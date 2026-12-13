import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 20b:8-9. Rabbi Shimon reports a tithe within the year. The Gemara tests whether three daughters must each bear triplets.
MODEL: Count the three daughters and their offspring only in one eligible year, excluding the original mother.
-/
namespace Talmud.TripletTally
open Catalog

def test (v : Person) (a b c : Nat) := v=«shimon-bar-yochai» ∧ 10≤3+a+b+c

theorem minimum (n : Nat) :
    test «shimon-bar-yochai» n 2 2 ↔ 3≤n := by
  simp [test] at * <;> omega

theorem necessity (a b c : Nat) (h : test «shimon-bar-yochai» a b c) :
    3≤a ∨ 3≤b ∨ 3≤c := by
  simp [test] at * <;> omega

end Talmud.TripletTally
