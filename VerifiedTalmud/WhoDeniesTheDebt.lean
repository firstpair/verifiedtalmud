import VerifiedTalmud.Catalog

namespace Talmud.WhoDeniesTheDebt
open Catalog

/- SOURCE: Ketubot 19a:7–10.
MODELING: Compare Rava's proposed identification of the speaker with Abaye's third-party qualification. Treat the opposing parties as distinct and these as candidate reconstructions only. -/

def debtCase (p : Person) (debtor : Prop) (admitted : Prop) := p=rava ∧ debtor ∧ admitted

def creditCase (p : Person) (lender : Prop) (harm : Prop) := p=abaye ∧ lender ∧ harm

theorem eliminatingAReading (debtor : Prop) (lender : Prop) (admitted : Prop) (harm : Prop) : debtCase rava debtor admitted ∨ creditCase abaye lender harm → ¬harm → debtor ∧ admitted ∧ ¬creditCase abaye lender harm := by
  unfold debtCase creditCase at *
  grind

theorem partyAloneInadequate (debtor : Prop) (lender : Prop) (admitted : Prop) (harm : Prop) : ¬admitted → ¬harm → ¬(debtor ↔ lender) → ¬debtCase rava debtor admitted ∧ ¬creditCase abaye lender harm := by
  unfold debtCase creditCase at *
  grind

end Talmud.WhoDeniesTheDebt
