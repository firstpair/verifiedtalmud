import VerifiedTalmud.Catalog

namespace Talmud.ThirdExamination
open Catalog
set_option autoImplicit false

def contrast (p : Person) (n : Nat) (a b : Prop) := p=«rabbi-natan-habavli» ∧ ((a ↔ n<3) ∧ (b ↔ n<4))

theorem split (n : Nat) (a b : Prop) (x : contrast «rabbi-natan-habavli» n a b) : (b ∧ ¬a ↔ n=3) ∧ (a → b) := by
  unfold contrast at *
  grind

theorem collapse (n : Nat) (a b : Prop) (x : contrast «rabbi-natan-habavli» n a b) (y : n≥3) : ((a ↔ b) ↔ n≥4) := by
  unfold contrast at *
  grind

end Talmud.ThirdExamination
