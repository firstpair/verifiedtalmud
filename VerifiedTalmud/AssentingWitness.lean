import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 60a:23-25. Reish Lakish infers underlying validity of assent where repetition is precluded. Rabbi Akiva’s comparison extends the procedure to the third witness.
MODEL: Test a rule requiring one full account followed by assent from all others. Assume each witness must qualify independently.
-/
namespace Talmud.AssentingWitness
open Catalog

def test (v : Person) (total assent : Nat) := v=«rabbi-shimon-b-lakish» ∧ total=2 ∧ assent+1=total ∨ v=«rabbi-akiva» ∧ total=3 ∧ assent+1=total

theorem criterion (n a : Nat) (h : test «rabbi-shimon-b-lakish» n a) :
    test «rabbi-akiva» (n+1) (a+1) ∧ ¬test «rabbi-akiva» (n+1) a := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

theorem boundary (n a : Nat) (h : test «rabbi-akiva» n a) :
    test «rabbi-shimon-b-lakish» (n-1) (a-1) ∧ a=2 := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-akiva»] at * <;> grind

end Talmud.AssentingWitness
