import VerifiedTalmud.Catalog

namespace Talmud.FirePan
open Catalog
set_option autoImplicit false

/-! Capacity is not actual volume. The distribution of contents
is an extra assumption throughout the comparison. -/
inductive Reading where | plain | larger
def authority : Reading → Option Person
  | .plain => none
  | .larger => some «rabbi-yose-b-chalafta»

def capacity (r : Reading) (today : Bool) :=
  if today then 3 else match r with | .plain => 4 | .larger => 6

def excess (n : Nat) := n - 3

theorem equal_capacity (t : Bool) :
    capacity .plain t = capacity .larger t ↔ t = true := by
  cases t <;> decide

theorem full_pan (r : Reading) :
    1 < excess (capacity r false) ↔ authority r = some «rabbi-yose-b-chalafta» := by
  cases r <;> decide

theorem exact_qab (load : Nat) : excess load = 1 ↔ load = 4 := by
  unfold excess
  omega

theorem one_qab (r : Reading) (load : Nat)
     (e : excess load = 1) :
    load < capacity r false ↔ authority r = some «rabbi-yose-b-chalafta» := by
  have k := (exact_qab load).mp e
  subst load
  cases r <;> decide

theorem partial_load :
    ¬ ∃ f : Nat → Option Person, ∀ r load, 3 ≤ load →
       load ≤ capacity r false → f (excess load) = authority r := by
  rintro ⟨f,h⟩
  have a := h .plain 4 (by decide) (by decide)
  have b := h .larger 4 (by decide) (by decide)
  exact (by decide : authority .plain ≠ authority .larger) (a.symm.trans b)

theorem handle_difference (ordinary special cubit : Nat)
    (h : ordinary < cubit) (d : 2*special = 3*cubit) :
    cubit < 2*(special - ordinary) := by
  omega

end Talmud.FirePan
