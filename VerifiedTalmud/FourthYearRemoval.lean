import VerifiedTalmud.Catalog

namespace Talmud.FourthYearRemoval
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:2:10–11.
MODELING: Two reports about the House of Shammai. Neither depends here on denial of holiness. -/

def rabbi (p : Person) (seventh : Prop) (fifth : Prop) (removal : Prop) := p=rabi ∧ (fifth ↔ ¬seventh) ∧ (removal ↔ ¬seventh)

def alternate (p : Person) (fifth : Prop) (removal : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ¬fifth ∧ ¬removal

theorem sharedYear (seventh : Prop) (fifth : Prop) (removal : Prop) : rabbi rabi seventh fifth removal ∧ alternate «rabban-shimon-b-gamliel-(ii)» fifth removal ↔ seventh ∧ ¬fifth ∧ ¬removal := by
  unfold rabbi alternate at *
  grind

theorem mixedDutiesExcluded (seventh : Prop) (fifth : Prop) (removal : Prop) : rabbi rabi seventh fifth removal ∨ alternate «rabban-shimon-b-gamliel-(ii)» fifth removal → (fifth ↔ removal) := by
  unfold rabbi alternate at *
  grind

end Talmud.FourthYearRemoval
