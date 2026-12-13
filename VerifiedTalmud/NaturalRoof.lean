import VerifiedTalmud.Catalog

namespace Talmud.NaturalRoof
open Catalog
set_option autoImplicit false

def space (p : Person) (f l w h : Nat) := p=«rabbi-yehudah-b-ilai» ∧ f≤l ∧ f≤w ∧ f≤h

theorem minimum (f l w h : Nat) : space «rabbi-yehudah-b-ilai» f l w h ↔ f≤min l (min w h) := by
  unfold space at *
  grind

theorem room (f l w h k : Nat) (a : space «rabbi-yehudah-b-ilai» f l w h) : space «rabbi-yehudah-b-ilai» (f+k) l w h ↔ k≤min l (min w h)-f := by
  unfold space at *
  grind

end Talmud.NaturalRoof
