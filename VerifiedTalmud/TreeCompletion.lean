import VerifiedTalmud.Catalog

namespace Talmud.TreeCompletion
open Catalog
set_option autoImplicit false

def anniversary (p : Person) (y n d : Nat) := p=«rav-zera» ∧ (n≤y ∧ d+n=y)

theorem offset (y n d : Nat) (h : anniversary «rav-zera» y n d) : (d+30≤y ↔ n≥30) ∧ (d+30=y ↔ n=30) := by
  unfold anniversary at *
  grind

theorem common (y a b d e : Nat) (h : anniversary «rav-zera» y a d) (k : anniversary «rav-zera» y b e) : (a<b ↔ e<d) ∧ (d=e ↔ a=b) := by
  unfold anniversary at *
  grind

end Talmud.TreeCompletion
