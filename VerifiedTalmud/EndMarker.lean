import VerifiedTalmud.Catalog

namespace Talmud.EndMarker
open Catalog

/- SOURCE: Sukkah 48a:5–8.
MODELING: Model the response about marking the end of use, contrasting the lamp case with the eating vessels cited from Rava for a large sukkah. Restrict to the proposed indicator for each size. -/

def endMarker (p : Person) (small : Prop) (lamp : Prop) (pots : Prop) := p=rava ∧ ((small ∧ lamp) ∨ (¬small ∧ pots))

theorem criterion (small : Prop) (lamp : Prop) (pots : Prop) : (endMarker rava small lamp pots ↔ endMarker rava (¬small) lamp pots) ↔ (lamp ↔ pots) := by
  unfold endMarker at *
  grind

theorem consequence (lamp : Prop) (pots : Prop) : endMarker rava True lamp pots ∧ endMarker rava False lamp pots ↔ lamp ∧ pots := by
  unfold endMarker at *
  grind

end Talmud.EndMarker
