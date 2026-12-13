import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 86a:16-17. Rabbi Ami explains Rabbi Meir through a majority of defective acts. The objection asks why even a minority would not suffice with a presumption.
MODEL: Test numerical support with a positive minority supported by the stated presumption. No weight for a tie is assumed in the objection.
-/
namespace Talmud.MinorityChallenge
open Catalog

def test (v : Person) (authority : Person) (bad good : Nat) := v=«rabbi-ammi» ∧ authority=«rabbi-meir» ∧ good<bad

theorem gap (b g : Nat) (h : b≠g) :
    (0<b ∧ ¬test «rabbi-ammi» «rabbi-meir» b g) ↔ 0<b ∧ b<g := by
  simp [test,«rabbi-ammi»,«rabbi-meir»] at * <;> omega

theorem reversal (b g k : Nat) (h : b≤g) :
    test «rabbi-ammi» «rabbi-meir» (b+k) g ↔ g-b<k := by
  simp [test,«rabbi-ammi»,«rabbi-meir»] at * <;> omega

end Talmud.MinorityChallenge
