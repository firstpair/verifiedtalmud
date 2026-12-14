import VerifiedTalmud.Catalog

namespace Talmud.VestmentSilence
open Catalog

/- SOURCE: Tamid 27a:14–15.
MODELING: Test the inference from naming sleep alone. Exhaustive means omission of walking licenses it. A reason for emphasizing sleep removes the need for this inference. -/

def wording (sleepOK : Prop) := ¬sleepOK

def inference (walkOK : Prop) (exhaustive : Prop) := exhaustive → walkOK

def answer (walkOK : Prop) := ¬walkOK

theorem limitOfSilence (sleepOK : Prop) (walkOK : Prop) (exhaustive : Prop) : wording sleepOK → answer walkOK → (inference walkOK exhaustive ↔ ¬exhaustive) := by
  unfold wording inference answer at *
  grind

theorem underdetermination (sleepOK : Prop) (exhaustive : Prop) : ¬exhaustive → wording sleepOK → ∀ b : Prop, inference b exhaustive ∧ ¬sleepOK := by
  unfold wording inference at *
  grind

end Talmud.VestmentSilence
