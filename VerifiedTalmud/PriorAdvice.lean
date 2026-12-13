import VerifiedTalmud.Catalog

namespace Talmud.PriorAdvice
open Catalog

/- SOURCE: Bava Batra 30b:3–5.
MODELING: Rava accepts the easier second defendant explanation for verbal advice. Test the reconciliation with the Rabbis, who disallow reliance after corroboration by signature. -/

def defense (p : Person) (advised : Prop) (signed : Prop) (easier : Prop) := p=rava ∧ (advised ∧ easier ∧ ¬signed)

theorem criterion (advised : Prop) (signed : Prop) (easier : Prop) : defense rava advised False easier ∧ ¬defense rava advised signed easier ↔ advised ∧ easier ∧ signed := by
  unfold defense at *
  grind

theorem consequence (advised : Prop) (signed : Prop) (easier : Prop) (h : advised ∧ ¬signed) : defense rava advised signed easier ↔ easier := by
  unfold defense at *
  grind

end Talmud.PriorAdvice
