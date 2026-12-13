import VerifiedTalmud.Catalog

namespace Talmud.UncertainPasserby
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 5:4:3–4.
MODELING: Distinguish an identity satisfying a prediction from a sufficiently established identity in the discussion of Tarfon's reported view. Model certainty as necessary, leaving the later count separate. -/

def someMatch (firstMatch : Prop) (secondMatch : Prop) := firstMatch ∨ secondMatch

def operative (p : Person) (firstMatch : Prop) (secondMatch : Prop) (certain : Prop) := p=«rabbi-tarfon» ∧ certain ∧ (firstMatch ∨ secondMatch)

theorem unresolvedIdentity (firstMatch : Prop) (secondMatch : Prop) (certain : Prop) : someMatch firstMatch secondMatch ∧ ¬operative «rabbi-tarfon» firstMatch secondMatch certain ↔ (firstMatch ∨ secondMatch) ∧ ¬certain := by
  unfold someMatch operative at *
  grind

theorem twoWaysToFail  : ¬operative «rabbi-tarfon» True False False ∧ ¬operative «rabbi-tarfon» False False True ∧ ¬someMatch False False ∧ someMatch True False := by
  unfold someMatch operative at *
  grind

end Talmud.UncertainPasserby
