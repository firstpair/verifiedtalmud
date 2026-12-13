import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 11b:5-6. Rabbi Meir gives two hundred in the disputed category where the Sages give one hundred.
MODEL: Aggregate independent contracts in dinars. Fix the category and exclude additions.
-/
namespace Talmud.SettlementAmounts
open Catalog

def test (v : Person) (cases due : Nat) := v=«rabbi-meir» ∧ due=200*cases

theorem premium (c d : Nat) (h : test «rabbi-meir» c d) :
    d-100*c=100*c ∧ (d=100*c ↔ c=0) := by
  simp [test] at * <;> omega

theorem collision (c d s : Nat) (h : test «rabbi-meir» c d) :
    d=100*s ↔ s=2*c := by
  simp [test] at * <;> omega

end Talmud.SettlementAmounts
