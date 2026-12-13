import VerifiedTalmud.Catalog

namespace Talmud.EgyptianGrandson
open Catalog
set_option autoImplicit false

def family (p : Person) (f s g : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (f=1 ∧ s=f+1 ∧ g=s+1)

theorem boundary (f s g : Nat) (h : family «rabbi-yehudah-b-ilai» f s g) : s<3 ∧ g≥3 ∧ g-3=0 := by
  unfold family at *
  grind

theorem delay (f s g k : Nat) (h : family «rabbi-yehudah-b-ilai» f s g) : (3≤f+k ↔ g≤f+k) ∧ (3≤s+k ↔ 0<k) := by
  unfold family at *
  grind

end Talmud.EgyptianGrandson
