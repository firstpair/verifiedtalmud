import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:6:3. The discussion around Shmuel’s court asks what later escort witnesses establish for the earlier days.
MODEL: Use a closed journey interval and allow continuous witness coverage beginning no earlier than captivity. Do not assign the anonymous objection or adjudicate personal status.
-/
namespace Talmud.EarlierCaptivityCoverage
open Catalog

def test (v : Person) (a b c : Nat) := v=«shmuel-(amora)» ∧ (a≤b ∧ b≤c)

theorem criterion (a b c : Nat) (h : test «shmuel-(amora)» a b c) :
    c-b=c-a ↔ b=a := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : test «shmuel-(amora)» a b c) :
    (c+d-a)-(c+d-b)=b-a := by
  simp [test] at * <;> grind

end Talmud.EarlierCaptivityCoverage
