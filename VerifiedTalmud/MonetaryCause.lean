import VerifiedTalmud.Catalog

namespace Talmud.MonetaryCause
open Catalog

/- SOURCE: Bava Kamma 105b:17–18.
MODELING: Eleazar son of Shimon recognizes potential monetary effect for this issue. Compare only the monetary element of liability. -/

def wide (p : Person) (direct : Prop) (causal : Prop) := p=«rabbi-elazar-b-shimon» ∧ (direct ∨ causal)

def strictRule (direct : Prop) := direct

theorem indirectCase (direct : Prop) (causal : Prop) : wide «rabbi-elazar-b-shimon» direct causal ∧ ¬strictRule direct ↔ causal ∧ ¬direct := by
  unfold wide strictRule at *
  grind

theorem noDistinction (direct : Prop) (causal : Prop) : (wide «rabbi-elazar-b-shimon» direct causal ↔ strictRule direct) ↔ (causal → direct) := by
  unfold wide strictRule at *
  grind

end Talmud.MonetaryCause
