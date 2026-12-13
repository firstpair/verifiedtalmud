import VerifiedTalmud.Catalog

namespace Talmud.TokenRedemption
open Catalog
set_option autoImplicit false

def account (p : Person) (v e a : Prop) := p=«shmuel-(amora)» ∧ (a → e) ∧ (v → e)

theorem gap (v e a : Prop) (h : account «shmuel-(amora)» v e a) (n : ¬e) : ¬v ∧ ¬a := by
  unfold account at *
  grind

theorem compatible (a b : Prop) : (account «shmuel-(amora)» True True a ∧ account «shmuel-(amora)» True True b ∧ ¬(a ↔ b)) ↔ (a ∧ ¬b ∨ b ∧ ¬a) := by
  unfold account at *
  grind

end Talmud.TokenRedemption
