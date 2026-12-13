import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 18a:3-4. Two proposed additions to Rava’s five are rejected because the offering is unavailable even to priests or inside the boundary.
MODEL: Count only these candidate additions, assuming no other bar to each if its eligibility premise holds.
-/
namespace Talmud.AdditionalGrounds
open Catalog

def test (v : Person) (priests inside : Bool) := (if v=«rava» then 5 else 0)+priests.toNat+inside.toNat

theorem fixed (p i : Bool) :
    test «rava» p i=5 ↔ p=false ∧ i=false := by
  cases p <;> cases i <;> decide

theorem single (p i : Bool) :
    test «rava» p i=6 ↔ p≠i := by
  cases p <;> cases i <;> decide

end Talmud.AdditionalGrounds
