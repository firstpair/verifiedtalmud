import VerifiedTalmud.Catalog

namespace Talmud.RiverException
open Catalog

/- SOURCE: Bava Metzia 27a:16.
MODELING: Compare the owner-only loss test with Shimon ben Yohai's recovery condition in Yohanan's report. -/

def scope (p : Person) (lost : Prop) (accessible : Prop) := p=«shimon-bar-yochai» ∧ lost ∧ accessible

def exception (lost : Prop) (accessible : Prop) := lost ∧ ¬accessible

theorem partitionOfLosses (lost : Prop) (accessible : Prop) : (scope «shimon-bar-yochai» lost accessible ∨ exception lost accessible) ↔ lost := by
  unfold scope exception at *
  grind

theorem limitsOfInaccessibility (lost : Prop) (accessible : Prop) : ¬scope «shimon-bar-yochai» lost accessible → (exception lost accessible ↔ lost) := by
  unfold scope exception at *
  grind

end Talmud.RiverException
