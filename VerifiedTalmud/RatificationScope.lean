import VerifiedTalmud.Catalog

namespace Talmud.RatificationScope
open Catalog

/- SOURCE: Bava Batra 154a:4–6.
MODELING: In Hisda’s explanation compare Meir’s waiver of further authentication after acknowledgment with the Rabbis’ demand for authentication. Only this evidentiary condition is modeled. -/

def ratificationScope (p : Person) (admits : Prop) (verified : Prop) := p=«rabbi-meir» ∧ (admits ∨ verified)

theorem criterion (admits : Prop) (verified : Prop) : ratificationScope «rabbi-meir» admits verified ∧ ¬verified ↔ admits ∧ ¬verified := by
  unfold ratificationScope at *
  grind

theorem consequence (verified : Prop) : ratificationScope «rabbi-meir» True verified ∧ ¬ratificationScope «rabbi-meir» False verified ↔ ¬verified := by
  unfold ratificationScope at *
  grind

end Talmud.RatificationScope
