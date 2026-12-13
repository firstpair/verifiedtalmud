import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:4:5. Rabbi Yudan defends Rav’s exclusion by examining whether both certifications depend on one signer.
MODEL: Test independence by removing the shared signer. Assume a pair required on the second signature and secure the first separately.
-/
namespace Talmud.OneWitnessDependency
open Catalog

def test (v w : Person) (n : Nat) := v=«rav» ∧ w=«rabbi-yudan» ∧ (n<2 ∧ 2≤n+1)

theorem criterion (n : Nat) :
    test «rav» «rabbi-yudan» n ↔ n=1 := by
  simp [test,«rav»,«rabbi-yudan»] at * <;> grind

theorem boundary (n : Nat) (h : test «rav» «rabbi-yudan» n) :
    ¬test «rav» «rabbi-yudan» (n+1) ∧ 2≤n+1 := by
  simp [test,«rav»,«rabbi-yudan»] at * <;> grind

end Talmud.OneWitnessDependency
