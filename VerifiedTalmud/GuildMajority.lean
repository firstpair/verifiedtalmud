import VerifiedTalmud.Catalog

namespace Talmud.GuildMajority
open Catalog
set_option autoImplicit false

def mix (p : Person) (j g a b : Nat) := p=«rava» ∧ (a≤j ∧ b≤g ∧ j<g ∧ b<a)

theorem outside (j g a b : Nat) (h : mix «rava» j g a b) : j-a<g-b ∧ g-b≥2 := by
  unfold mix at *
  grind

theorem margin (j g a b : Nat) (h : mix «rava» j g a b) : (g-b)-(j-a)=(g-j)+(a-b) ∧ (g-b)-(j-a)≥2 := by
  unfold mix at *
  grind

end Talmud.GuildMajority
