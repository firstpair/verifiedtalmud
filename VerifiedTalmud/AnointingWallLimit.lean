import VerifiedTalmud.Catalog

namespace Talmud.AnointingWallLimit
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 2:1:8.
MODELING: Rabbi Yose ben Hanina supplies a necessary condition for liability outside the wall. Compare with a hypothetical inference from the broad eating language, without resolving the further anointing debate. -/

def limit (p : Person) (pureTithe : Prop) (entered : Prop) (departed : Prop) (liable : Prop) := p=«rabbi-yose-b-chanina» ∧ (liable → pureTithe ∧ entered ∧ departed)

def insideHistory (entered : Prop) (departed : Prop) := entered ∧ departed

theorem missingHistory (pureTithe : Prop) (entered : Prop) (departed : Prop) (liable : Prop) : limit «rabbi-yose-b-chanina» pureTithe entered departed liable → ¬insideHistory entered departed → ¬liable := by
  unfold limit insideHistory at *
  grind

theorem necessaryOnly (pureTithe : Prop) (entered : Prop) (departed : Prop) : (limit «rabbi-yose-b-chanina» pureTithe entered departed True ∧ limit «rabbi-yose-b-chanina» pureTithe entered departed False) ↔ pureTithe ∧ insideHistory entered departed := by
  unfold limit insideHistory at *
  grind

end Talmud.AnointingWallLimit
