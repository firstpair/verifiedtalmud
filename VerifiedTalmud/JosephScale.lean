import VerifiedTalmud.Inheritance
import VerifiedTalmud.Catalog

namespace Talmud.JosephScale
open Catalog
set_option autoImplicit false

open Inheritance

/- Represent the two sons' combined entitlement in a common unit. -/
def comparison (respondent father : Person) (ordinary extra : Nat) :=
  respondent = «abaye» ∧ father = «joseph» ∧ ordinary+extra = ordinary+ordinary

theorem palm_limit (u x : Nat) :
    comparison «abaye» «joseph» u x ↔ x = u := by
  simp [comparison]

theorem pools_test (n : Nat) (q : Pools) :
    comparison «abaye» «joseph» (brother n q) (first n q - brother n q)
      ∧ first n q ≥ brother n q ↔ q.equal = 0 := by
  rw [palm_limit,← double_iff n q]
  omega

theorem two_thirds (n : Nat) (q : Pools) (hp : 0 < q.doubled)
    (h : comparison «abaye» «joseph» (brother n q) (first n q - brother n q))
    (ge : first n q ≥ brother n q) :
    3*first n q = 2*(first n q + n*brother n q) ↔ n = 1 :=
  two_thirds_iff n q ((pools_test n q).mp ⟨h,ge⟩) hp

end Talmud.JosephScale
