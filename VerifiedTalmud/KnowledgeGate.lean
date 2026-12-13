import VerifiedTalmud.Catalog

namespace Talmud.KnowledgeGate
open Catalog
set_option autoImplicit false

def barred (p : Person) (k h : Prop) := p=«rav-ashi» ∧ (¬k ∨ ¬h)

theorem specific (k h : Prop) : (barred «rav-ashi» k h ∧ k) ↔ k ∧ ¬h := by
  unfold barred at *
  grind

theorem cure (k h : Prop) : (barred «rav-ashi» k h ∧ ¬ barred «rav-ashi» k True) ↔ k ∧ ¬h := by
  unfold barred at *
  grind

end Talmud.KnowledgeGate
