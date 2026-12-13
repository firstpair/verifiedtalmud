import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 11a:10-13. Rava allows collection from free property. The answers supply the other document conditions but deny publicity.
MODEL: Fix qualified delivery, readable text and the required formalities. Limit recovery to available free assets.
-/
namespace Talmud.PersianCollection
open Catalog

def test (v : Person) (claim free collected : Nat) := v=«rava» ∧ collected=min claim free

theorem shortfall (c f a : Nat) (h : test «rava» c f a) :
    c-a=c-f ∧ (a=c ↔ c≤f) := by
  simp [test] at * <;> omega

theorem release (c f a k : Nat) (h : test «rava» c f a) :
    test «rava» c (f+k) a ↔ k=0 ∨ c≤f := by
  simp [test] at * <;> omega

end Talmud.PersianCollection
