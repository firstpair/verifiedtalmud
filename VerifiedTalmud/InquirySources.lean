import VerifiedTalmud.Catalog

namespace Talmud.InquirySources
open Catalog
set_option autoImplicit false

def inquiries (a b : Nat) := (a=3 ∧ b=4)

theorem combination (a b : Nat) (x : inquiries a b) : a+b=7 ∧ a<7 ∧ b<7 := by
  unfold inquiries at *
  grind

theorem duplication (a b k : Nat) (x : inquiries a b) : (a+b-k=7 ↔ k=0) ∧ a+b-1=6 := by
  unfold inquiries at *
  grind

end Talmud.InquirySources
