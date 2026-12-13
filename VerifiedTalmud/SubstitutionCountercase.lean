import VerifiedTalmud.Catalog

namespace Talmud.SubstitutionCountercase
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 4:4:10.
MODELING: Compare the broad exclusion reported by Zeira with the reply restricting it to genuine impurity. Assume genuine impurity entails unfitness everywhere. The final textual difficulty remains. -/

def wide (p : Person) (here : Prop) (elsewhere : Prop) (effective : Prop) := p=«rav-zera» ∧ (¬here ∧ ¬elsewhere → ¬effective)

def limited (unclean : Prop) (effective : Prop) := unclean → ¬effective

theorem counterexampleProfile (here : Prop) (elsewhere : Prop) (unclean : Prop) (effective : Prop) : limited unclean effective ∧ ¬wide «rav-zera» here elsewhere effective ↔ ¬unclean ∧ ¬here ∧ ¬elsewhere ∧ effective := by
  unfold wide limited at *
  grind

theorem implicationUnderGenuineImpurity (here : Prop) (elsewhere : Prop) (unclean : Prop) (effective : Prop) : (unclean → ¬here ∧ ¬elsewhere) → wide «rav-zera» here elsewhere effective → limited unclean effective := by
  unfold wide limited at *
  grind

end Talmud.SubstitutionCountercase
