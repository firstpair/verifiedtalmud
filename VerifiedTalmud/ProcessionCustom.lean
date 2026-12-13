import VerifiedTalmud.Catalog

namespace Talmud.ProcessionCustom
open Catalog

/- SOURCE: Sanhedrin 20a:7.
MODELING: Compare local custom with Yehuda's universal proposal. Formalize the appeal to David as requiring separation of groups and only two possible positions. A single procession is distinguished from a general rule. -/

def custom (localFront : Prop) (womenFront : Prop) := womenFront ↔ localFront

def yehuda (p : Person) (womenFront : Prop) := p=«rabbi-yehudah-b-ilai» ∧ womenFront

def precedent (p : Person) (womenFront : Prop) (kingBehind : Prop) (apart : Prop) := p=«king-david» ∧ kingBehind ∧ (apart → womenFront)

theorem dependenceOnCustom (localFront : Prop) (womenFront : Prop) (kingBehind : Prop) (apart : Prop) : precedent «king-david» womenFront kingBehind apart → apart → yehuda «rabbi-yehudah-b-ilai» womenFront ∧ (custom localFront womenFront ↔ localFront) := by
  unfold custom yehuda precedent at *
  grind

theorem whatTheObservationCannotForce  : precedent «king-david» False True False ∧ custom False False ∧ ¬yehuda «rabbi-yehudah-b-ilai» False := by
  unfold custom yehuda precedent at *
  grind

end Talmud.ProcessionCustom
