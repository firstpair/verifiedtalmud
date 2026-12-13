import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 77a:10. Two transmissions reverse the attribution of nasal and oral odor to Shmuel and the baraita.
MODEL: For a case with either or both reported features let r select the reversed transmission and compare Shmuel’s attributed test with the other test. Leave the transmitter of the reversal unspecified in the index.
-/
namespace Talmud.PolypusReversal
open Catalog

def test (v : Person) (r n o : Prop) := v=«shmuel-(amora)» ∧ ((r ∧ o) ∨ (¬r ∧ n))

theorem criterion (n o : Prop) :
    (test «shmuel-(amora)» False n o ∧ test «shmuel-(amora)» True n o) ↔ n ∧ o := by
  simp [test] at * <;> grind

theorem boundary (r n o : Prop) :
    (test «shmuel-(amora)» r n o ↔ test «shmuel-(amora)» r o n) ↔ (n ↔ o) := by
  simp [test] at * <;> grind

end Talmud.PolypusReversal
