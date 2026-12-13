import VerifiedTalmud.Catalog

namespace Talmud.PaymentRecalled
open Catalog

/- SOURCE: Bava Batra 175a:5–7.
MODELING: Rabba’s corrected report concerns heirs quoting their father’s later recollection. The first version concerned repayment by the heirs. Track which narrative a version accepts under either initial instruction. -/

def accepts (p : Person) (corrected quotesFather ordered : Prop) := p=«rabbah-b-nachmani» ∧ (corrected ↔ quotesFather) ∧ ¬ordered

theorem switched (q : Prop) : accepts «rabbah-b-nachmani» True q False ↔ ¬accepts «rabbah-b-nachmani» False q False := by
  unfold accepts at *
  grind

theorem order (q : Prop) : (∃ v, accepts «rabbah-b-nachmani» v q True) ↔ False := by
  unfold accepts at *
  grind

end Talmud.PaymentRecalled
