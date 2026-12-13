import VerifiedTalmud.Catalog

namespace Talmud.HillelCohorts
open Catalog
set_option autoImplicit false

/- Conditional on treating the three categories as a partition.
   A second model allows overlap between the two groups of thirty. -/
def roster (teacher : Person) (one two middle : Nat) :=
  teacher = «hillel» ∧ one + two + middle = 80

theorem middle_count (m : Nat) :
    roster «hillel» 30 30 m ↔ m = 20 := by
  simp [roster]
  omega

theorem overlap (both middle : Nat) (h : both ≤ 30)
    (r : roster «hillel» 30 (30-both) middle) :
    middle = 20 + both := by
  have := r.2
  omega

theorem disjoint (both : Nat) (h : both ≤ 30) :
    roster «hillel» 30 (30-both) 20 ↔ both = 0 := by
  simp [roster]
  omega

end Talmud.HillelCohorts
