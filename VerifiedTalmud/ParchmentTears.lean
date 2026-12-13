import VerifiedTalmud.Catalog

namespace Talmud.ParchmentTears
open Catalog
set_option autoImplicit false

def sew (p : Person) (n : Nat) (g s : Prop) := p=«rava» ∧ (s ∧ (n=2 ∨ n=3 ∧ g))

theorem process (n : Nat) (s : Prop) : (sew «rava» n True s ∧ ¬sew «rava» n False s) ↔ n=3 ∧ s := by
  unfold sew at *
  grind

theorem extension (g s : Prop) (x : sew «rava» 2 g s) : (sew «rava» 3 g s ↔ g) ∧ ¬sew «rava» 3 g False := by
  unfold sew at *
  grind

end Talmud.ParchmentTears
