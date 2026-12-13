import VerifiedTalmud.Catalog

namespace Talmud.RoyalOath
open Catalog
set_option autoImplicit false

def king (p : Person) (t b s : Prop) := p=«rabbi-akiva» ∧ (¬t ∧ b ∧ s)

theorem uniform (t b s : Prop) (x : king «rabbi-akiva» t b s) : ¬((t ∨ b ∨ s) → t ∧ b ∧ s) := by
  unfold king at *
  grind

theorem oneCase (t b s : Prop) (x : king «rabbi-akiva» t b s) : (t ∨ b ∨ s) ∧ (b ↔ s) ∧ ¬(b → t) := by
  unfold king at *
  grind

end Talmud.RoyalOath
