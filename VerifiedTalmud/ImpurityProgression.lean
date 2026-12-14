import VerifiedTalmud.Catalog

namespace Talmud.ImpurityProgression
open Catalog
set_option autoImplicit false

def ladder (p : Person) (h t k : Nat) := p=«rabbi-yose-b-chalafta» ∧ (t=h+1 ∧ k=t+1)

theorem pressure (h t k : Nat) (x : ladder «rabbi-yose-b-chalafta» h t k) : (3≤h ↔ 4≤t ∧ 5≤k) := by
  unfold ladder at *
  grind

theorem cap (h t k : Nat) (x : ladder «rabbi-yose-b-chalafta» h t k) (y : k=4) : h=2 ∧ t=3 ∧ ¬(ladder «rabbi-yose-b-chalafta» 3 t k) := by
  unfold ladder at *
  grind

end Talmud.ImpurityProgression
