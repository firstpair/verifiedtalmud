import VerifiedTalmud.Catalog

namespace Talmud.GenerationalBar
open Catalog
set_option autoImplicit false

def permanent (p : Person) (b : Nat → Prop) := p=«lot» ∧ (∀ n, 0<n → b n)

theorem tail (b : Nat → Prop) (k : Nat) (h : permanent «lot» b) : permanent «lot» (fun n => b (k+n)) := by
  exact ⟨h.1,fun _ a => h.2 _ (by omega)⟩

theorem cutoff (k : Nat) : ¬permanent «lot» (fun n => n≤k) := by
  intro h
  have := h.2 (k+1) (by omega)
  omega

end Talmud.GenerationalBar
