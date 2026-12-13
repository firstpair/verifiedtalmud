import VerifiedTalmud.Catalog
/-! 56b:8. ACCOUNTING Written settlements and acknowledgments of payment in Judah’s examples. A maneh is one hundred zuz. -/
namespace Talmud.ReceiptShares
open Catalog

def receipt (p : Person) (face paid : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ ((face = 200 ∧ paid = 100) ∨ (face = 100 ∧ paid = 50))

theorem split (f a : Nat) (h : receipt «rabbi-yehudah-b-ilai» f a) : f-a = a ∧ f = 2*a := by
  unfold receipt at h; omega

theorem recover (f a g b : Nat) (h : receipt «rabbi-yehudah-b-ilai» f a) (k : receipt «rabbi-yehudah-b-ilai» g b) :
    f-a = g-b ↔ f = g := by
  have := split f a h
  have := split g b k
  omega

end Talmud.ReceiptShares
