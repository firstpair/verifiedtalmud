import VerifiedTalmud.Catalog

namespace Talmud.InheritedGifts
open Catalog
set_option autoImplicit false

def reward (p : Person) (l h : Nat) (a b : Prop) := p=«rebbi-abba-b-kahana» ∧ (l<h ∧ a ∧ b)

theorem contrast (l h : Nat) (a b : Prop) (x : reward «rebbi-abba-b-kahana» l h a b) : (a ↔ b) ∧ ¬((a ↔ b) → l=h) := by
  unfold reward at *
  grind

theorem cutoff (l h k : Nat) (a b : Prop) (x : reward «rebbi-abba-b-kahana» l h a b) (u : l<k) (v : k≤h) : ¬(a ↔ k≤l) ∧ (b ↔ k≤h) := by
  unfold reward at *
  grind

end Talmud.InheritedGifts
