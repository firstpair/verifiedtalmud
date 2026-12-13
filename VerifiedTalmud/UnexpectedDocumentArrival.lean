import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:1:2. An expedited journey of five days replaces the expected ten in the proposed divorce scenario.
MODEL: Model the surprise interval only, without settling which designation or place determines effectiveness.
-/
namespace Talmud.UnexpectedDocumentArrival
open Catalog

def test (a e t : Nat) := a≤t ∧ t<e

theorem criterion (a e t : Nat) (h : test a e t) :
    a<e ∧ (t-a)+(e-t)=e-a := by
  simp [test] at * <;> grind

theorem boundary (t : Nat) :
    test 5 10 t ↔ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by
  simp [test] at * <;> omega

end Talmud.UnexpectedDocumentArrival
