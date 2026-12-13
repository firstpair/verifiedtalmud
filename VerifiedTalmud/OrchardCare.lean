import VerifiedTalmud.Catalog

namespace Talmud.OrchardCare
open Catalog
set_option autoImplicit false

def garden (p : Person) (n g w h : Nat) := p=«rabbi-elazar-b-pedat» ∧ (g≤n ∧ w=n ∧ h≤g)

theorem gap (n g w h : Nat) (x : garden «rabbi-elazar-b-pedat» n g w h) : n-g≤w-h ∧ (g<n → h<w) := by
  unfold garden at *
  grind

theorem equal (n g w h : Nat) (x : garden «rabbi-elazar-b-pedat» n g w h) (k : h=w) : g=n ∧ h=g := by
  unfold garden at *
  grind

end Talmud.OrchardCare
