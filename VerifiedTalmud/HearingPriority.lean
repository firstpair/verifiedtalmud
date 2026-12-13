import VerifiedTalmud.Catalog

namespace Talmud.HearingPriority
open Catalog
set_option autoImplicit false

def wait (p : Person) (w : Prop) (a b i j : Nat) := p=«rava» ∧ ((w ∧ i=b ∧ j=0) ∨ (¬w ∧ i=0 ∧ j=a))

theorem switch (a b i j k l : Nat) (x : wait «rava» False a b i j) (y : wait «rava» True a b k l) : k=i+b ∧ l+a=j := by
  unfold wait at *
  grind

theorem aggregate (a b i j k l : Nat) (x : wait «rava» False a b i j) (y : wait «rava» True a b k l) : (i+j=k+l ↔ a=b) ∧ (i+j<k+l ↔ a<b) := by
  unfold wait at *
  grind

end Talmud.HearingPriority
