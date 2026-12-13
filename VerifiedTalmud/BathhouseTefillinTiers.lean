import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:3:10. The middle bathhouse class distinguishes leaving tefillin in place from putting them on.
MODEL: Represent the three described rooms by ordered levels and encode the resulting state from the prior one.
-/
namespace Talmud.BathhouseTefillinTiers
open Catalog

def test (x : Nat) (p : Prop) := x=0 ∨ (x=1 ∧ p)

theorem criterion (x : Nat) :
    test x True ∧ ¬test x False ↔ x=1 := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (p : Prop) (q : x≤y) (h : test y p) :
    test x p := by
  simp [test] at * <;> grind

end Talmud.BathhouseTefillinTiers
