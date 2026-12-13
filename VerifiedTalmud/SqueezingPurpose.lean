import VerifiedTalmud.Catalog
/-! 145a:8. Preserve the distinction between exemption and permission. -/
namespace Talmud.SqueezingPurpose
open Catalog

inductive Vegetable where | boiled | pickled deriving DecidableEq
def status (p : Person) (_v : Vegetable) (juice : Bool) : Bool × Bool :=
  (p = «shmuel-(amora)» && !juice, false)
theorem same (a b : Vegetable) (x y : Bool) : status «shmuel-(amora)» a x = status «shmuel-(amora)» b y ↔ x = y := by
  cases x <;> cases y <;> simp [status]
theorem gap (v : Vegetable) :
    (status «shmuel-(amora)» v false).2 = (status «shmuel-(amora)» v true).2 ∧
    (status «shmuel-(amora)» v false).1 ≠ (status «shmuel-(amora)» v true).1 := by simp [status]

end Talmud.SqueezingPurpose
