import VerifiedTalmud.Catalog

namespace Talmud.EarlyExile
open Catalog
set_option autoImplicit false

def advanced (p : Person) (v e : Nat) := p=«ulla» ∧ (v=e+2)

theorem boundary (v e k : Nat) (x : advanced «ulla» v e) : (e+k<v ↔ k≤1) ∧ (e+k=v ↔ k=2) := by
  unfold advanced at *
  grind

theorem value (v e : Nat) (x : advanced «ulla» v e) : (v=852 ↔ e=850) ∧ ¬(v=e+1) := by
  unfold advanced at *
  grind

end Talmud.EarlyExile
