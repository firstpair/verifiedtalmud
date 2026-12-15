import VerifiedTalmud.Catalog
/-! 83a:10. The number is the trees, the flag whether they count as separate trees. A buyer of three trees acquires the ground between them; Rabbi Yirmeya asks about three branches of one tree that look like three trees, which decides the flag. The dilemma is not resolved here. The arguments are as before. With fewer than three trees there is no acquisition of the ground in any case. -/
namespace Talmud.ThreeBranchesOfOneTree
open Catalog

def words : List String := ["בעי", "רבי", "ירמיה", "מכר", "לו", "שלשה", "בדי", "אילן", "מהו"]

abbrev acquiresGround (trees : Nat) (separateTrees : Bool) : Bool := separateTrees && decide (3 ≤ trees)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["בעי", "רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 5 = ["מכר", "לו", "שלשה", "בדי", "אילן"]) ∧
    (acquiresGround 3 true = true ∧ acquiresGround 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 3 = ["בעי", "רבי", "ירמיה"]) ∧
    (acquiresGround 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeBranchesOfOneTree
