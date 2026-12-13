import VerifiedTalmud.Catalog

namespace Talmud.FishRecognition
open Catalog
set_option autoImplicit false

def body (p : Person) (n h s : Nat) := p=«ulla» ∧ (h≤n ∧ s≤n ∧ n≤h ∧ n≤s)

theorem count (n h s : Nat) (a : h≤n) (b : s≤n) : body «ulla» n h s ↔ h+s=2*n := by
  unfold body at *
  grind

theorem missing (n h s : Nat) (a : h<n) (b : s≤n) : ¬ body «ulla» n h s ∧ h+s<2*n := by
  unfold body at *
  grind

end Talmud.FishRecognition
