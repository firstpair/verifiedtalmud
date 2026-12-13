import VerifiedTalmud.Catalog
/-! 22a:4–7. Count people identified in the narrative, not the number actually entitled to the world to come. -/
namespace Talmud.MarketArrivals
open Catalog

inductive Visitor where | jailer | firstJester | secondJester deriving DecidableEq
def identified (p : Person) (stage : Nat) : List Visitor :=
  if p ≠ «elijah» ∨ stage = 0 then [] else if stage = 1 then [.jailer] else [.jailer,.firstJester,.secondJester]
theorem sequence (n : Nat) : (identified «elijah» n).length ≠ 2 := by
  unfold identified; split <;> first | decide | split <;> decide
theorem pair (n : Nat) : (.firstJester ∈ identified «elijah» n ↔ .secondJester ∈ identified «elijah» n) ∧
    (.secondJester ∈ identified «elijah» n → .jailer ∈ identified «elijah» n) := by
  unfold identified; split <;> first | decide | split <;> decide
theorem witness : (.jailer ∉ identified «elijah» 0) ∧ (.jailer ∈ identified «elijah» 1) ∧
    (identified «elijah» 2).length = 3 := by decide

end Talmud.MarketArrivals
