import VerifiedTalmud.Catalog

namespace Talmud.WorkerAgency
open Catalog
set_option autoImplicit false

def concern (p : Person) (grocer worker : Bool) :=
  if p = «rav-zera» then grocer else worker

theorem divergence (g w : Bool) :
    concern «rav-zera» g w ≠ w ↔ (g && !w) || (!g && w) = true := by
  cases g <;> cases w <;> decide

theorem role_blind (f : Nat → Bool) :
    ¬∀ g w : Bool, f (g.toNat + w.toNat) = concern «rav-zera» g w := by
  intro h
  have a := h true false
  have b := h false true
  simp [concern] at a b
  grind

end Talmud.WorkerAgency
