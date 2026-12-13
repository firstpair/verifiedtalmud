import VerifiedTalmud.Catalog

namespace Talmud.JudicialIndependence
open Catalog

/- SOURCE: Sanhedrin 7b:5.
MODELING: Nahman bar Kohen’s parallel descriptions transmitted by Dimi. Formalize their opposed consequences with stability and its negation. Do not assume these cover every judge. -/

def teaching (p : Person) (independent : Prop) (seeks : Prop) (stable : Prop) := p=«rav-dimi» ∧ (independent → stable) ∧ (seeks → ¬stable)

theorem incompatibleTraits (independent : Prop) (seeks : Prop) (stable : Prop) : teaching «rav-dimi» independent seeks stable → ¬(independent ∧ seeks) := by
  unfold teaching at *
  grind

theorem middleCase (independent : Prop) (seeks : Prop) : ¬independent → ¬seeks → teaching «rav-dimi» independent seeks True ∧ teaching «rav-dimi» independent seeks False := by
  unfold teaching at *
  grind

end Talmud.JudicialIndependence
