import VerifiedTalmud.Catalog

namespace Talmud.FeedingOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (f t : Nat) := p=«rav» ∧ f<t

theorem delay (f t k : Nat) (x : order «rav» f t) : order «rav» (f+k) t ↔ k<t-f := by
  unfold order at *
  grind

theorem all (f t u : Nat) (a : order «rav» f t) (x : t≤u) : order «rav» f u ∧ ¬order «rav» u f := by
  unfold order at *
  grind

end Talmud.FeedingOrder
