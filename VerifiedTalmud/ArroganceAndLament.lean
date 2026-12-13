import VerifiedTalmud.Catalog

namespace Talmud.ArroganceAndLament
open Catalog

/- SOURCE: Sotah 5a:12–14.
MODELING: Compare Rabbi Elazar's lament teaching and the two reported subjects of the noncoexistence saying. Treat the alternatives separately as implications. -/

def lamentRule (p : Person) (arrogant : Prop) (lament : Prop) := p=«rabbi-elazar-b-pedat» ∧ (arrogant → lament)

def prideRule (arrogant : Prop) (coexist : Prop) := arrogant → ¬coexist

def speechRule (coexist : Prop) (slander : Prop) := slander → ¬coexist

theorem lamentAndSeparation (arrogant : Prop) (lament : Prop) (coexist : Prop) : lamentRule «rabbi-elazar-b-pedat» arrogant lament → prideRule arrogant coexist → arrogant → lament ∧ ¬coexist := by
  unfold lamentRule prideRule at *
  grind

theorem variantDiscrimination (arrogant : Prop) (lament : Prop) (coexist : Prop) (slander : Prop) : lamentRule «rabbi-elazar-b-pedat» arrogant lament → speechRule coexist slander → ¬prideRule arrogant coexist → arrogant ∧ lament ∧ ¬slander := by
  unfold lamentRule prideRule speechRule at *
  grind

end Talmud.ArroganceAndLament
