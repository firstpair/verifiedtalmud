import VerifiedTalmud.Catalog

namespace Talmud.AuthorityAfterBetrothal
open Catalog

/- SOURCE: Ketubot 39a:5–6.
MODELING: Model Abaye's answer to Rava on who receives the payment, holding all other conditions fixed. Compare complete departure from paternal authority with a proposed extension to betrothal alone. The joint vow power is evidence that departure at betrothal is incomplete. -/

def selfPayment (p : Person) (maturity : Prop) (marriage : Prop) := p=abaye ∧ (maturity ∨ marriage)

def extended (maturity : Prop) (marriage : Prop) (betrothal : Prop) := maturity ∨ marriage ∨ betrothal

theorem limitOfAnalogy (maturity : Prop) (marriage : Prop) (betrothal : Prop) : extended maturity marriage betrothal ∧ ¬selfPayment abaye maturity marriage ↔ betrothal ∧ ¬maturity ∧ ¬marriage := by
  unfold selfPayment extended at *
  grind

theorem marriageAsTheDecisiveChange (maturity : Prop) : ¬(selfPayment abaye maturity False ↔ selfPayment abaye maturity True) ↔ ¬maturity := by
  unfold selfPayment at *
  grind

end Talmud.AuthorityAfterBetrothal
