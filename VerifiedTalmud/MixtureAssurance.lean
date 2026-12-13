import VerifiedTalmud.Catalog

namespace Talmud.MixtureAssurance
open Catalog
set_option autoImplicit false

def sample (p : Person) (u l a b : Nat) := p=«ravina-(i)» ∧ (l<u ∧ a≤u ∧ b≤l ∧ l<a+b)

theorem guarantee (u l a b : Nat) (x : sample «ravina-(i)» u l a b) : 0<a ∧ a≥a+b-l := by
  unfold sample at *
  grind

theorem border (u l : Nat) (x : l<u) : ¬sample «ravina-(i)» u l 0 l ∧ sample «ravina-(i)» u l 1 l := by
  unfold sample at *
  grind

end Talmud.MixtureAssurance
