import VerifiedTalmud.Catalog

namespace Talmud.DeferredGift
open Catalog
set_option autoImplicit false

def reservation (p : Person) (d t u : Nat) := p=«rabbi-ila-jerusalem» ∧ (d=t ∧ t<u)

theorem interval (d t u : Nat) (x : reservation «rabbi-ila-jerusalem» d t u) : ∃ k, t≤k ∧ k<u ∧ d≤k := by
  unfold reservation at x
  exact ⟨t,by grind⟩

theorem notDeferred (d t u : Nat) (x : reservation «rabbi-ila-jerusalem» d t u) : d<u ∧ ¬ reservation «rabbi-ila-jerusalem» d u u ∧ ¬ reservation «rabbi-ila-jerusalem» u t d := by
  unfold reservation at *
  grind

end Talmud.DeferredGift
