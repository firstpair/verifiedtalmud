import VerifiedTalmud.Catalog

namespace Talmud.WineBackflow
open Catalog

/- SOURCE: Avodah Zarah 72b:1–2.
MODELING: Hiyya’s contact explanation supplies an alternative to treating the flowing stream as a connection. Model the observation as explainable by either route. -/

def wineBackflow (p : Person) (contact : Prop) (stream : Prop) (forbidden : Prop) := p=«rabbi-chiyya» ∧ ((forbidden ↔ contact ∨ stream))

theorem criterion (contact : Prop) (stream : Prop) (forbidden : Prop) (h : wineBackflow «rabbi-chiyya» contact stream forbidden) (f : forbidden) (c : ¬contact) : stream := by
  unfold wineBackflow at *
  grind

theorem consequence (contact : Prop) : wineBackflow «rabbi-chiyya» contact True True ∧ wineBackflow «rabbi-chiyya» contact False True ↔ contact := by
  unfold wineBackflow at *
  grind

end Talmud.WineBackflow
