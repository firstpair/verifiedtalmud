import VerifiedTalmud.Catalog

namespace Talmud.PriestlyResponse
open Catalog
set_option autoImplicit false

def answer (p : Person) (q i : Prop) := (q → i) ∧ (p=«zadok-the-priest» ∧ q ∨ p=«abiathar» ∧ ¬q)

theorem needed (q i : Prop) (x : answer «zadok-the-priest» q i) : i ∧ ¬answer «abiathar» q i := by
  have distinct : «zadok-the-priest» ≠ «abiathar» := by decide
  unfold answer at *
  grind

theorem converse (q : Prop) (x : answer «abiathar» q False) : answer «abiathar» q True ∧ ¬answer «zadok-the-priest» q True := by
  have distinct : «zadok-the-priest» ≠ «abiathar» := by decide
  unfold answer at *
  grind

end Talmud.PriestlyResponse
