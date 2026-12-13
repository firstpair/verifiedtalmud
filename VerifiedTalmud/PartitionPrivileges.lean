import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 65a:3-6. Rav preserves ancestral privileges and Shmuel denies their automatic survival on partition.
MODEL: Count established access, ladder, window and water rights only, with no later express agreement.
-/
namespace Talmud.PartitionPrivileges
open Catalog

def test (v : Person) (access other : Nat) := if v=«rav» then access+other else 0

theorem agreement (a b : Nat) :
    test «rav» a b=test «shmuel-(amora)» a b ↔ a=0 ∧ b=0 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> omega

theorem transfer (a b n : Nat) :
    test «rav» (a-n) (b+n)=test «rav» a b ↔ n≤a := by
  simp [test] at * <;> omega

end Talmud.PartitionPrivileges
