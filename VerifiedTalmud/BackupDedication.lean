import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 24a:1-2. Rabbi Meir agrees that the backup retains sanctity. Providing two against a need for one reveals concern about losing one.
MODEL: Model evidentiary redundancy as capacity to cover the requirement despite one loss. This is not a general law of intention.
-/
namespace Talmud.BackupDedication
open Catalog

def test (v : Person) (required designated : Nat) := v=«rabbi-meir» ∧ 0<required ∧ required≤designated-1

theorem minimum (n : Nat) :
    test «rabbi-meir» 1 n ↔ 2≤n := by
  simp [test] at * <;> omega

theorem margin (r d n : Nat) (h : test «rabbi-meir» r d) :
    test «rabbi-meir» r (d-n) ↔ n≤d-r-1 := by
  simp [test] at * <;> omega

end Talmud.BackupDedication
