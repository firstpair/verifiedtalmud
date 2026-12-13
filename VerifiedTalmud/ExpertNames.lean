import VerifiedTalmud.Catalog

namespace Talmud.ExpertNames
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 1:1:4.
MODELING: Akiva answers his son with a necessary expertise condition, compared to a recognition-only qualification. No claim that expertise alone authorizes. -/

def full (p : Person) (appearance : Prop) (namesKnown : Prop) (authorized : Prop) := p=Person.akiva ∧ (authorized → appearance ∧ namesKnown)

def weak (appearance : Prop) (authorized : Prop) := authorized → appearance

theorem whatNamesAdd (appearance : Prop) (namesKnown : Prop) (authorized : Prop) : weak appearance authorized ∧ ¬full Person.akiva appearance namesKnown authorized ↔ authorized ∧ appearance ∧ ¬namesKnown := by
  unfold full weak at *
  grind

theorem equalEffect (appearance : Prop) (namesKnown : Prop) : ((full Person.akiva appearance namesKnown True ↔ weak appearance True) ∧ (full Person.akiva appearance namesKnown False ↔ weak appearance False)) ↔ (appearance → namesKnown) := by
  unfold full weak at *
  grind

end Talmud.ExpertNames
