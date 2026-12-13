import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 89a:6. Rav Anan reports Shmuel’s allocation of proof against local writing custom.
MODEL: For conflicting claims that he wrote or did not write the contract, compare the two claimants to the usual practice.
-/
namespace Talmud.CustomAndProof
open Catalog

def test (v : Person) (custom claimWritten : Prop) := v=«shmuel-(amora)» ∧ ¬(custom ↔ claimWritten)

theorem exclusive (c : Prop) :
    test «shmuel-(amora)» c True ↔ ¬test «shmuel-(amora)» c False := by
  simp [test] at * <;> grind

theorem reverse (c p : Prop) :
    test «shmuel-(amora)» (¬c) (¬p) ↔ test «shmuel-(amora)» c p := by
  simp [test] at * <;> grind

end Talmud.CustomAndProof
