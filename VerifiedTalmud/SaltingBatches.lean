import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 11b:2. Shmuel permits several pieces salted together when one is needed. A separate account describes successive choices.
MODEL: Consider simultaneous batches only, each with a distinct required piece. Count spare pieces freely included with a required one. No position on the separate practice.
-/
namespace Talmud.SaltingBatches
open Catalog

def plan (v : Person) (needed spare batches : Nat) :=
  v=«shmuel-(amora)» ∧ batches≤needed ∧ (0<needed+spare → 0<batches)

theorem feasible (n s : Nat) :
    (∃ b, plan «shmuel-(amora)» n s b) ↔ s=0 ∨ n>0 := by
  constructor
  · rintro ⟨b,h⟩; unfold plan at h; omega
  · intro h; exact ⟨n,rfl,by omega,by omega⟩

theorem individual (n s : Nat) :
    plan «shmuel-(amora)» n s (n+s) ↔ s=0 := by
  simp [plan] <;> omega

end Talmud.SaltingBatches
