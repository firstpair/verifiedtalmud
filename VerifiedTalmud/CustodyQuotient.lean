import VerifiedTalmud.Catalog
/-! 49b:6–8. CLASSIFICATION Class numbers are arbitrary. The renter joins one of two classes according to the two versions of the dispute. -/
namespace Talmud.CustodyQuotient
open Catalog

inductive Role where | free | paid | borrower | renter deriving DecidableEq
def groupOf (p : Person) (likePaid : Bool) (r : Role) :=
  if p ≠ «rav-nahman-b-yitzhak» then 0 else
  match r with
  | .free => 1 | .paid => 2 | .borrower => 3 | .renter => if likePaid then 2 else 1

theorem image (b : Bool) (n : Nat) :
    (∃ r, groupOf «rav-nahman-b-yitzhak» b r = n) ↔ 1 ≤ n ∧ n ≤ 3 := by
  constructor
  · rintro ⟨r,rfl⟩; cases r <;> cases b <;> decide
  · intro h
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl|rfl|rfl
    · exact ⟨.free, by simp [groupOf]⟩
    · exact ⟨.paid, by simp [groupOf]⟩
    · exact ⟨.borrower, by simp [groupOf]⟩

theorem movable (r : Role) : groupOf «rav-nahman-b-yitzhak» true r ≠ groupOf «rav-nahman-b-yitzhak» false r ↔ r = .renter := by
  cases r <;> decide

end Talmud.CustodyQuotient
