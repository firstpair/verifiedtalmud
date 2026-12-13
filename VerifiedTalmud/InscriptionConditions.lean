import VerifiedTalmud.Catalog
/-! 21a:10. DISPUTE Represent the extra naming requirement, without resolving the interpretation of the name in the following discussion. -/
namespace Talmud.InscriptionConditions
open Catalog

def liable (via source : Person) (written marked named : Bool) := written = true ∧ marked = true ∧
  ((via = «rabbi-shimon-b-yehudah» ∧ source = «shimon-bar-yochai») → named = true)

theorem gap (w m n : Bool) :
    (w = true ∧ m = true ∧ ¬liable «rabbi-shimon-b-yehudah» «shimon-bar-yochai» w m n) ↔
    w = true ∧ m = true ∧ n = false := by
  cases w <;> cases m <;> cases n <;> simp [liable]

theorem required (w m n : Bool) (h : liable «rabbi-shimon-b-yehudah» «shimon-bar-yochai» w m n) :
    w = true ∧ m = true ∧ n = true := ⟨h.1,h.2.1,h.2.2 ⟨rfl,rfl⟩⟩

end Talmud.InscriptionConditions
