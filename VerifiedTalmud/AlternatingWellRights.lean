import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 27b:10-12. Rav Hisda reports to Rav Nahman a well shared on alternating days.
MODEL: Number days from zero for the initial user. Analyze timing of the entitlement only. The subsequent dispute and remedies are outside the model.
-/
namespace Talmud.AlternatingWellRights
open Catalog

def test (v w : Person) (d n : Nat) := v=«rav-chisda» ∧ w=«rav-nachman-b-yaakov» ∧ (d=2*n)

theorem criterion (d n : Nat) (h : test «rav-chisda» «rav-nachman-b-yaakov» d n) :
    test «rav-chisda» «rav-nachman-b-yaakov» (d+2) (n+1) ∧ ¬(∃ k : Nat, test «rav-chisda» «rav-nachman-b-yaakov» (d+1) k) := by
  constructor
  · simp [test] at * <;> omega
  · rintro ⟨k,hk⟩
    simp [test] at * <;> omega

theorem boundary (d n k : Nat) (h : test «rav-chisda» «rav-nachman-b-yaakov» d n) :
    (∃ j : Nat, test «rav-chisda» «rav-nachman-b-yaakov» (d+k) j) ↔ ∃ r : Nat, k=2*r := by
  simp [test] at *
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j-n, by omega⟩
  · rintro ⟨r,hr⟩
    exact ⟨n+r, by omega⟩

end Talmud.AlternatingWellRights
