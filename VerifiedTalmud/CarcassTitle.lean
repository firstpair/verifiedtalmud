import VerifiedTalmud.Catalog

namespace Talmud.CarcassTitle
open Catalog

/- SOURCE: Bava Kamma 54a:9.
MODELING: Rava requires title to the remains and excludes the stated disqualified consecrated case. Model a necessary condition for pit liability. -/

def carcassTitle (p : Person) (liable : Prop) (title : Prop) (consecrated : Prop) := p=rava ∧ ((liable → title) ∧ (consecrated → ¬title))

theorem criterion (liable : Prop) (title : Prop) (consecrated : Prop) (h : carcassTitle rava liable title consecrated) : ¬(liable ∧ consecrated) := by
  unfold carcassTitle at *
  grind

theorem consequence : carcassTitle rava True True False ∧ carcassTitle rava False True False := by
  unfold carcassTitle at *
  grind

end Talmud.CarcassTitle
