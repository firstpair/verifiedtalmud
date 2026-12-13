import VerifiedTalmud.Catalog

namespace Talmud.DefectiveDocument
open Catalog
set_option autoImplicit false

def concern (p : Person) (e c : Prop) := p=«rabbah-b-nachmani» ∧ (e ∨ c)

theorem exception (e c : Prop) : concern «rabbah-b-nachmani» e c ∧ ¬e ↔ c ∧ ¬e := by
  unfold concern at *
  grind

theorem blank (e : Prop) : concern «rabbah-b-nachmani» e True ∧ ¬concern «rabbah-b-nachmani» e False ↔ ¬e := by
  unfold concern at *
  grind

end Talmud.DefectiveDocument
