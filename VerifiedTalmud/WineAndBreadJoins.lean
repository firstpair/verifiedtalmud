import VerifiedTalmud.Catalog

namespace Talmud.WineAndBreadJoins
open Catalog

/- SOURCE: Eruvin 72a:1–2.
MODELING: Test the report demanding both acts for wine against the initial reading of the Sages' disjunction. Courtyard means the bread arrangement is present and alleyWine the wine arrangement. No resolution outside these paragraphs is assumed. -/

def joint (courtyard : Prop) (alleyWine : Prop) := courtyard ∧ alleyWine

def choice (courtyard : Prop) (alleyWine : Prop) := courtyard ∨ alleyWine

theorem separatingArrangements (courtyard : Prop) (alleyWine : Prop) : choice courtyard alleyWine ∧ ¬joint courtyard alleyWine ↔ ¬(courtyard ↔ alleyWine) := by
  unfold joint choice at *
  grind

theorem forceOfTheWineObjection (courtyard : Prop) (alleyWine : Prop) : alleyWine → ¬courtyard → choice courtyard alleyWine ∧ ¬joint courtyard alleyWine ∧ choice True alleyWine ∧ joint True alleyWine := by
  unfold joint choice at *
  grind

end Talmud.WineAndBreadJoins
