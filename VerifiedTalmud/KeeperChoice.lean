import VerifiedTalmud.Catalog

namespace Talmud.KeeperChoice
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 3:1:3.
MODELING: Formalize the proposed suspicion when payment replaces an oath after additional demands. Compare Yose's reading of the oath as an available relief. Suspicion is evidential, separate from eligibility. -/

def switchCase (offers : Prop) (pays : Prop) (swears : Prop) := offers ∧ pays ∧ ¬swears

def inference (offers : Prop) (pays : Prop) (swears : Prop) (suspect : Prop) := switchCase offers pays swears → suspect

def allowed (pays : Prop) (swears : Prop) := pays ∨ swears

theorem paymentDespiteSuspicion (offers : Prop) (pays : Prop) (swears : Prop) (suspect : Prop) : switchCase offers pays swears → inference offers pays swears suspect → allowed pays swears ∧ suspect := by
  unfold inference allowed switchCase at *
  grind

theorem avoidingSuspicion (offers : Prop) (pays : Prop) (swears : Prop) (suspect : Prop) : offers → inference offers pays swears suspect → ¬suspect → (allowed pays swears ↔ swears) := by
  unfold inference allowed switchCase at *
  grind

end Talmud.KeeperChoice
