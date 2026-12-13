import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 9:6:10-11. Rabbi Yohanan restricts conversion of the Paschal animal itself to recovery after the owners’ atonement.
MODEL: Test the necessary chronology for a lost animal only. Assume loss at l is no later than recovery r and require atonement a strictly before r. This is not sufficient for every offering.
-/
namespace Talmud.RecoveredPaschalTiming
open Catalog

def test (v : Person) (l a r : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (l≤r ∧ a<r)

theorem criterion (l a r : Nat) :
    test «rabbi-yochanan-b-napacha» l a r ↔ max l (a+1)≤r := by
  simp [test] at * <;> omega

theorem boundary (l a r k : Nat) (q : test «rabbi-yochanan-b-napacha» l a r) :
    test «rabbi-yochanan-b-napacha» l (a+k) r ↔ k<r-a := by
  simp [test] at * <;> omega

end Talmud.RecoveredPaschalTiming
