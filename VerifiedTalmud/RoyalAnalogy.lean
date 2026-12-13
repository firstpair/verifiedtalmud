import VerifiedTalmud.Catalog

namespace Talmud.RoyalAnalogy
open Catalog
set_option autoImplicit false

def appeal (p : Person) (b k a j : Prop) := p=«yerovam-(son-of-nebat)» ∧ (b ∧ (b → a) ∧ (k → j))

theorem gap (b k a j : Prop) (x : appeal «yerovam-(son-of-nebat)» b k a j) (h : ¬j) : a ∧ ¬k := by
  unfold appeal at *
  grind

theorem needed (k : Prop) : (appeal «yerovam-(son-of-nebat)» True k True False ∧ ¬ appeal «yerovam-(son-of-nebat)» True k False False) ↔ ¬k := by
  unfold appeal at *
  grind

end Talmud.RoyalAnalogy
