import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 32b:5. Rabbi Meir allows both consequences for the false two-hundred-zuz claim, unlike the Sages.
MODEL: Count independent cases and the monetary component only. Compare the combination with the rule excluding the second consequence upon payment.
-/
namespace Talmud.CombinedConsequences
open Catalog

def test (v : Person) (cases amount joint : Nat) := v=«rabbi-meir» ∧ amount=200*cases ∧ joint=cases

theorem recover (c a j : Nat) (h : test «rabbi-meir» c a j) :
    a=200*j ∧ (j=0 ↔ a=0) := by
  simp [test] at * <;> omega

theorem merge (c a j d b k : Nat) (h : test «rabbi-meir» c a j) (x : test «rabbi-meir» d b k) :
    test «rabbi-meir» (c+d) (a+b) (j+k) := by
  simp [test] at * <;> omega

end Talmud.CombinedConsequences
