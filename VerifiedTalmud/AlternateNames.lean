import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 56a:17. Rabbi Meir extends the wording to additional appellations.
MODEL: Compare the proposed restricted scope and the expanded textual scope. Count records using the principal name alone, another appellation alone, or both.
-/
namespace Talmud.AlternateNames
open Catalog

def test (v : Person) (principal alternate both covered : Nat) := v=«rabbi-meir» ∧ covered=principal+alternate+both

theorem increment (p a b c : Nat) (h : test «rabbi-meir» p a b c) :
    c-(p+b)=a ∧ p+b≤c := by
  simp [test] at * <;> omega

theorem doubleCount (p a b c : Nat) (h : test «rabbi-meir» p a b c) :
    p+b+(a+b)=c ↔ b=0 := by
  simp [test] at * <;> omega

end Talmud.AlternateNames
