import VerifiedTalmud.Catalog

namespace Talmud.SealedOpening
open Catalog
set_option autoImplicit false

def distribution (p : Person) (intact broken frontage surrounding : Nat) :=
  p=«abaye» ∧ frontage=4*intact ∧ surrounding=broken

theorem change (n m a b f g x y : Nat) (h : distribution «abaye» n m f x) (k : distribution «abaye» a b g y)
    (fixed : n+m=a+b) : f+4*x=g+4*y ∧ (f<g ↔ y<x) := by
  unfold distribution at *
  grind

theorem recover (n m a b f g x y : Nat) (h : distribution «abaye» n m f x) (k : distribution «abaye» a b g y)
    (fixed : n+m=a+b) : (f=g ↔ x=y) ∧ (f=g → n=a ∧ m=b) := by
  unfold distribution at *
  grind

end Talmud.SealedOpening
