import VerifiedTalmud.Catalog

namespace Talmud.DescentAndAscent
open Catalog

/- SOURCE: Shabbat 41a:4.
MODELING: Compare a context-free reading of Rav’s reported criticism with the directional qualification in the answer, within the two stages of bathing alone. -/

def broad (p : Person) (covered : Prop) (criticized : Prop) := p=rav ∧ (criticized ↔ covered)

def limited (p : Person) (descent : Prop) (covered : Prop) (criticized : Prop) := p=rav ∧ (criticized ↔ descent ∧ covered)

theorem pointOfDivergence (descent : Prop) (covered : Prop) (criticized : Prop) : ¬(broad rav covered criticized ↔ limited rav descent covered criticized) ↔ covered ∧ ¬descent := by
  unfold broad limited at *
  grind

theorem inferringContext (descent : Prop) (covered : Prop) (criticized : Prop) : covered → ¬criticized → limited rav descent covered criticized → ¬descent ∧ ¬broad rav covered criticized := by
  unfold broad limited at *
  grind

end Talmud.DescentAndAscent
