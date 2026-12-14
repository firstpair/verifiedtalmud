import VerifiedTalmud.Catalog
/-! 107a:4. The flags mark Babylonian practice and a lease for grain. Rav Yehuda taught that a field leased for grain may be sown with legumes. Ravin cites the mishna forbidding it; Rav Yehuda answers “this for us, that for them”: in the Land of Israel a lease for grain excludes legumes. -/
namespace Talmud.GrainFieldSownWithLegumes
open Catalog

def words : List String := ["תבואה", "לא", "יזרענה", "קטנית", "[וכו']:", "מתני", "ליה", "רב", "יהודה", "לרבין", "תבואה", "יזרענה", "קטנית", "א\"ל", "והא", "אנן", "תנן", "תבואה", "לא", "יזרענה", "קטנית", "א\"ל", "לא", "קשיא", "הא", "לן", "והא", "להו"]

abbrev maySowLegumes (ourPlace contractedForGrain : Bool) : Bool := ourPlace || !contractedForGrain

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 4 = ["מתני", "ליה", "רב", "יהודה"]) else
  if p = «ravin» then decide ((words.drop 9).take 1 = ["לרבין"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 10).take 3 = ["תבואה", "יזרענה", "קטנית"]) ∧
    (maySowLegumes true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 14).take 7 = ["והא", "אנן", "תנן", "תבואה", "לא", "יזרענה", "קטנית"]) ∧
    (maySowLegumes false true = false ∧ maySowLegumes p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GrainFieldSownWithLegumes
