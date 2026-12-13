import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 24b:3-5. Shmuel’s list of four bread exemptions includes the son’s interrupted naziriteship. Allocated peace-offering money retains its destination.
MODEL: Contrast money available for this exempt offering with unallocated funds directed to a communal gift. Do not treat all four alike financially.
-/
namespace Talmud.UnspecifiedOfferings
open Catalog

def test (v : Person) (total unallocated other : Nat) := if v=«shmuel-(amora)» then total-unallocated-other else 0

theorem balance (t u o : Nat) (h : u+o≤t) :
    test «shmuel-(amora)» t u o+u+o=t := by
  simp [test] at * <;> omega

theorem positive (t u o : Nat) :
    0<test «shmuel-(amora)» t u o ↔ u+o<t := by
  simp [test] at * <;> omega

end Talmud.UnspecifiedOfferings
