import VerifiedTalmud.Catalog

namespace Talmud.PurgingAlternatives
open Catalog
set_option autoImplicit false

def purge (p : Person) (h o f : Prop) (t d : Nat) := p=«rabbi-yose-b-chalafta» ∧ (h ∨ o ∨ f ∧ d≤t)

theorem wait (h o f : Prop) (t d : Nat) (x : purge «rabbi-yose-b-chalafta» h o f t d) (y : t<d) : h ∨ o := by
  unfold purge at *
  grind

theorem change (h o f : Prop) (t d : Nat) : (purge «rabbi-yose-b-chalafta» h o f (t+1) d ∧ ¬purge «rabbi-yose-b-chalafta» h o f t d) ↔ ¬h ∧ ¬o ∧ f ∧ d=t+1 := by
  unfold purge at *
  grind

end Talmud.PurgingAlternatives
