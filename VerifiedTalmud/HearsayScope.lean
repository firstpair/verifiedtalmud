import VerifiedTalmud.Catalog

namespace Talmud.HearsayScope
open Catalog

/- SOURCE: Shabbat 145b:2–3.
MODELING: Contrast Ami's restricted reading with Asi's broader eligibility condition. Marriage marks testimony permitting remarriage, eligible a subject on which a woman may testify. Use the second Asi catalog entry because the text pairs him with Ami. Treat both clauses as necessary conditions. -/

def narrow (p : Person) (marriage : Prop) (accepted : Prop) := p=«rabbi-ammi» ∧ (accepted → marriage)

def wide (p : Person) (eligible : Prop) (accepted : Prop) := p=«rabbi-assi» ∧ (accepted → eligible)

theorem firstbornCase (marriage : Prop) (eligible : Prop) (accepted : Prop) : accepted → ¬marriage → ¬narrow «rabbi-ammi» marriage accepted ∧ (wide «rabbi-assi» eligible accepted ↔ eligible) := by
  unfold narrow wide at *
  grind

theorem noConverseTransfer (marriage : Prop) (eligible : Prop) (accepted : Prop) : (marriage → eligible) → narrow «rabbi-ammi» marriage accepted → wide «rabbi-assi» eligible accepted ∧ wide «rabbi-assi» True True ∧ ¬narrow «rabbi-ammi» False True := by
  unfold narrow wide at *
  grind

end Talmud.HearsayScope
