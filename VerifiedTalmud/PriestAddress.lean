import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 5:4:8. Rav Naḥman bar Jacob counts the priests called. Rav Ḥisda addresses the tribe even with one priest.
MODEL: Use the plural for groups of at least two and exclude an empty assembly.
-/
namespace Talmud.PriestAddress
open Catalog

def test (v : Person) (n : Nat) := 0<n ∧ (v=«rav-chisda» ∨ 2≤n)

theorem split (n : Nat) :
    (test «rav-chisda» n ∧ ¬test «rav-nachman-b-yaakov» n) ↔ n=1 := by
  simp [test,«rav-nachman-b-yaakov»,«rav-chisda»] at * <;> omega

theorem departure (n k : Nat) (_h : test «rav-nachman-b-yaakov» n) :
    (test «rav-chisda» (n-k) ∧ ¬test «rav-nachman-b-yaakov» (n-k)) ↔ k+1=n := by
  simp [test,«rav-nachman-b-yaakov»,«rav-chisda»] at * <;> omega

end Talmud.PriestAddress
