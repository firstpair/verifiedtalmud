import VerifiedTalmud.Catalog

namespace Talmud.StoneMeasure
open Catalog
set_option autoImplicit false

def handful (p : Person) (h a b : Nat) := p=«rabbi-yose-b-chalafta» ∧ a+b≤h

theorem add (h a b k : Nat) (x : handful «rabbi-yose-b-chalafta» h a b) : handful «rabbi-yose-b-chalafta» h (a+k) b ↔ k≤h-(a+b) := by
  unfold handful at *
  grind

theorem repack (h a b k : Nat) (x : handful «rabbi-yose-b-chalafta» h a b) (s : k≤b) : handful «rabbi-yose-b-chalafta» h (a+k) (b-k) ∧ handful «rabbi-yose-b-chalafta» h b a := by
  unfold handful at *
  grind

end Talmud.StoneMeasure
