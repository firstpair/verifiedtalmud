import VerifiedTalmud.Catalog

namespace Talmud.CategoryException
open Catalog

/- SOURCE: Niddah 51a:9.
MODELING: Read the response at class level following the translation. Compare the ordinary preparation requirement for food with an exceptional item. Preserve the alternative attribution. -/

def rule (ordinary : Prop) (exception : Prop) (needs : Prop) := needs ↔ ordinary ∧ ¬exception

def uniform (ordinary : Prop) (needs : Prop) := needs ↔ ordinary

theorem failureOfTransfer (ordinary : Prop) (exception : Prop) (needs : Prop) : rule ordinary exception needs → (¬uniform ordinary needs ↔ ordinary ∧ exception) := by
  unfold rule uniform at *
  grind

theorem noRecovery  : rule True True False ∧ rule False False False ∧ ¬rule True False False := by
  unfold rule at *
  grind

end Talmud.CategoryException
