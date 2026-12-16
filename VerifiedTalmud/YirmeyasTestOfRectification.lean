import VerifiedTalmud.Catalog
/-! 36a:9. Rabbi Yirmeya’s question continues on 36b with the carcass prohibition. In Rabbi Akiva’s argument consuming the whole item leaves none of it to give away. The continuation contrasts the two legal classifications. Giving the entire item is feasible before any consumption and impossible after positive consumption. This models the feasibility argument alone. -/
namespace Talmud.YirmeyasTestOfRectification
open Catalog

def words : List String := ["במאי", "קא", "מיפלגי", "אמר", "ר'", "ירמיה"]

abbrev available336 (stock eaten gift : Nat) := eaten + gift ≤ stock

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 5).take 1 = ["ירמיה"]) else
  false

theorem textualCase (n g : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 6 = ["במאי", "קא", "מיפלגי", "אמר", "ר'", "ירמיה"]) ∧
    (available336 n n g ↔ g = 0) := by
  refine ⟨by decide, ?_⟩
  unfold available336
  omega

theorem consequence (e n : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 3 = ["במאי", "קא", "מיפלגי"]) ∧
    (e > 0 → available336 n 0 n ∧ ¬ available336 n e n) := by
  refine ⟨by decide, ?_⟩
  unfold available336
  omega

end Talmud.YirmeyasTestOfRectification
