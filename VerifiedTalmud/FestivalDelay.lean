import VerifiedTalmud.Catalog

namespace Talmud.FestivalDelay
open Catalog

/- SOURCE: Temurah 18b:6–9.
MODELING: Rav Zevid’s report preserves the Sukkot reading by positing illness at Shavuot. Ashi reads the festival as Shavuot itself. Test compatibility with these explanations only, without counting days of liability during illness. -/

def fits (p : Person) (late ill : Prop) :=
 (p=«rav-zevid» ∧ late ∧ ill) ∨ (p=«rav-ashi» ∧ ¬late)

theorem dependence (l : Prop) : ((fits «rav-zevid» l True ∨ fits «rav-ashi» l True) ∧ ¬(fits «rav-zevid» l False ∨ fits «rav-ashi» l False)) ↔ l := by
  unfold fits at *
  grind

theorem gap (l i : Prop) : ¬fits «rav-zevid» l i ∧ ¬fits «rav-ashi» l i ↔ l ∧ ¬i := by
  unfold fits at *
  grind

end Talmud.FestivalDelay
