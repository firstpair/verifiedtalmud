import VerifiedTalmud.Catalog

namespace Talmud.PeaceRecovery
open Catalog
set_option autoImplicit false

def account (p : Person) (r c : Prop) := p=«rav-chisda» ∧ r ∧ c

theorem force (r c : Prop) (h : account «rav-chisda» r c) : ¬(r → ¬c) ∧ ¬(c → ¬r) := by
  unfold account at *
  grind

theorem contrast (r c : Prop) (h : account «rav-chisda» r c) (k : Prop) : (c ↔ k) ↔ k := by
  unfold account at *
  grind

end Talmud.PeaceRecovery
