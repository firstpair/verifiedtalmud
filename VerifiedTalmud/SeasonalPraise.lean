import VerifiedTalmud.Catalog

namespace Talmud.SeasonalPraise
open Catalog
set_option autoImplicit false

def praise (p : Person) (s t : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (t ∨ s)

theorem distinguish (s t : Prop) : (praise «rabbi-eliezer-b-hyrcanus» s t ∧ ¬s) ↔ t ∧ ¬s := by
  unfold praise at *
  grind

theorem analogy (t : Prop) : (praise «rabbi-eliezer-b-hyrcanus» True t ∧ praise «rabbi-eliezer-b-hyrcanus» False t) ↔ t := by
  unfold praise at *
  grind

end Talmud.SeasonalPraise
