import VerifiedTalmud.Catalog

namespace Talmud.ReaderPronunciation
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:4:6.
MODELING: Isolate the pronunciation objection to selection. Do not rely on the conflicting directions of the he and het substitution in the witnesses. -/

def bar (listed : Prop) (clear : Prop) := listed ∧ ¬clear

theorem individualException (listed : Prop) (clear : Prop) : listed ∧ ¬bar listed clear ↔ listed ∧ clear := by
  unfold bar at *
  grind

theorem whenOriginMatters (clear : Prop) : ¬(bar True clear ↔ bar False clear) ↔ ¬clear := by
  unfold bar at *
  grind

end Talmud.ReaderPronunciation
