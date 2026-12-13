import VerifiedTalmud.Catalog

namespace Talmud.RivalIteration
open Catalog
set_option autoImplicit false

def chain (f : Nat → Prop) := (f 0 ∧ ∀ n, f n → f (n+1))

theorem iterate (f : Nat → Prop) (x : chain f) (n : Nat) : f n := by
  induction n with
  | zero => exact x.1
  | succ n ih => exact x.2 n ih

theorem restart (f : Nat → Prop) (x : chain f) (k : Nat) : chain (fun n => f (k+n)) := by
  exact ⟨iterate f x k, fun n h => x.2 (k+n) h⟩

end Talmud.RivalIteration
