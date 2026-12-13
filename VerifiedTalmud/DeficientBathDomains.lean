import VerifiedTalmud.Catalog
/-! 79a:15. DISPUTE Retrospective status of items immersed in a bath subsequently found deficient. -/
namespace Talmud.DeficientBathDomains
open Catalog

inductive Status where | impure | suspended | pure deriving DecidableEq
def status (p : Option Person) (privateArea : Bool) : Status :=
  if p = some «shimon-bar-yochai» then if privateArea then .suspended else .pure else .impure

theorem difference (a : Bool) : status (some «shimon-bar-yochai») a ≠ status none a := by cases a <;> decide

theorem distinguish (a b : Bool) :
    status none a = status none b ∧ (status (some «shimon-bar-yochai») a = status (some «shimon-bar-yochai») b ↔ a = b) := by
  cases a <;> cases b <;> decide

end Talmud.DeficientBathDomains
