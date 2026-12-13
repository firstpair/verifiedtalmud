import VerifiedTalmud.Catalog

namespace Talmud.ReturnThreat
open Catalog
set_option autoImplicit false

def risk (p : Person) (k a d r : Prop) := p=«rabbi-yohanan-b-nuri» ∧ ((a → d) ∧ (d → ¬r) ∧ k)

theorem chain (k a d r : Prop) (x : risk «rabbi-yohanan-b-nuri» k a d r) : (a → ¬r) ∧ (r → ¬a ∧ ¬d) := by
  unfold risk at *
  grind

theorem awareness (a : Prop) : risk «rabbi-yohanan-b-nuri» True a a (¬a) ∧ (risk «rabbi-yohanan-b-nuri» True a False True ↔ ¬a) := by
  unfold risk at *
  grind

end Talmud.ReturnThreat
