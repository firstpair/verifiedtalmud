import VerifiedTalmud.Catalog
/-! 82b:2. Shmuel endorses Abba Shaul’s limited permission. For an eligible tool only, model rental credits in whole units with no extra charges. The comparison with wear assumes the rental income exceeds depreciation. No numerical test of eligibility is inferred. -/
namespace Talmud.RentalCredit
open Catalog

def balance (p : Person) (debt : Nat) (rents : List Nat) : Nat :=
  if p = «abba-shaul» then rents.foldl (fun x y => x - y) debt else debt
theorem credit (d : Nat) (xs : List Nat) : balance «abba-shaul» d xs = d - xs.sum := by
  simp only [balance, ite_true]
  induction xs generalizing d with
  | nil => simp
  | cons a xs ih => simp only [List.foldl_cons, ih, Nat.sub_sub, List.sum_cons]
theorem discharge (d : Nat) (xs : List Nat) : balance «abba-shaul» d xs = 0 ↔ d ≤ xs.sum := by
  rw [credit]; omega
theorem benefit (d rent wear : Nat) (h : wear < rent) (cap : rent ≤ d) :
    balance «abba-shaul» d [rent] + wear < d := by
  rw [credit]; simp; omega

end Talmud.RentalCredit
