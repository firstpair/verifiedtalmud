import VerifiedTalmud.Catalog

namespace Talmud.AtonementAnalogy
open Catalog

/- SOURCE: Keritot 7a:12.
MODELING: Use the proposed analogy attached to Rava's retraction only as an argument under examination. Repentance is a necessary condition for the compared offerings in this argument. -/

def baseline (repentance : Prop) (offering : Prop) := offering → repentance

def transfer (repentance : Prop) (offering : Prop) (day : Prop) := (offering → repentance) → (day → repentance)

theorem necessaryRepentance (repentance : Prop) (offering : Prop) (day : Prop) : baseline repentance offering → transfer repentance offering day → ¬offering → day → repentance := by
  unfold baseline transfer at *
  grind

theorem whatAWiderScopeDefeats (repentance : Prop) (offering : Prop) (day : Prop) : baseline repentance offering → day → ¬repentance → ¬offering ∧ ¬transfer repentance offering day := by
  unfold baseline transfer at *
  grind

end Talmud.AtonementAnalogy
