import VerifiedTalmud.Catalog

namespace Talmud.SuccessionAndTenth
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:10:7.
MODELING: Read the bracketed argument as giving two necessary criteria. Distinguish automatic succession from the later question of personal appointment. -/

def succession (templeService : Prop) (sonSucceeds : Prop) := sonSucceeds → templeService

def offering (sonSucceeds : Prop) (tenth : Prop) := tenth → sonSucceeds

theorem excludedCase (templeService : Prop) (sonSucceeds : Prop) (tenth : Prop) : ¬templeService → succession templeService sonSucceeds → offering sonSucceeds tenth → ¬sonSucceeds ∧ ¬tenth := by
  unfold succession offering at *
  grind

theorem noConverseEntitlement (templeService : Prop) (sonSucceeds : Prop) : succession templeService sonSucceeds ∧ offering sonSucceeds True ∧ offering sonSucceeds False ↔ sonSucceeds ∧ templeService := by
  unfold succession offering at *
  grind

end Talmud.SuccessionAndTenth
