import VerifiedTalmud.Catalog
/-! 38b:9–11. SOURCE Rava on worn threads and Samuel’s measure. DISPUTE the text leaves the kind of knot unresolved. MODELING one worn group and one intact group. -/
namespace Talmud.FringeRemnants
open Catalog

def acceptable (rule : Person) (needed left : Nat) := rule = «shmuel-(amora)» ∧ needed ≤ left

theorem gap (a b n : Nat) (h : a ≤ b) :
    (acceptable «shmuel-(amora)» a n ↔ acceptable «shmuel-(amora)» b n) ↔ n < a ∨ b ≤ n := by
  simp [acceptable]
  omega

theorem robust (a b n : Nat) :
    acceptable «shmuel-(amora)» a n ∧ acceptable «shmuel-(amora)» b n ↔ max a b ≤ n := by
  simp [acceptable]
  omega

theorem exactLoss (length needed worn : Nat) (p : 0 < needed) :
    acceptable «shmuel-(amora)» needed (length-worn) ↔ needed + worn ≤ length := by
  simp [acceptable]
  omega

end Talmud.FringeRemnants
