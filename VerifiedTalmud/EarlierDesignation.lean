import VerifiedTalmud.Catalog

namespace Talmud.EarlierDesignation
open Catalog

/- SOURCE: Bekhorot 60b:14–17.
MODELING: Together concerns the final emergence only. Earlier denotes a separate initial eleventh designation in the proposed rebuttal. Rabbi's position denies that such a designation dislodges the tenth. -/

def rebuttal (together : Prop) (earlier : Prop) (removed : Prop) := together ∧ earlier ∧ removed

def rabbi (p : Person) (earlier : Prop) (removed : Prop) := p=rabi ∧ (earlier → ¬removed)

theorem conflictInRebuttal (together : Prop) (earlier : Prop) (removed : Prop) : rebuttal together earlier removed → ¬rabbi rabi earlier removed := by
  unfold rebuttal rabbi at *
  grind

theorem simultaneityInsufficient (together : Prop) : together → rabbi rabi True False ∧ rabbi rabi False False ∧ ¬rebuttal together True False := by
  unfold rebuttal rabbi at *
  grind

end Talmud.EarlierDesignation
