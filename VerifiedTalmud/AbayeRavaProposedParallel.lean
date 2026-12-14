import VerifiedTalmud.Catalog
/-! 115b:2. Use the positions of the four names in the question. The later pair is named before either member of the earlier pair. No alignment of opinions is assumed. Check the distinct positions and the intervening word introducing the proposed comparison. -/
namespace Talmud.AbayeRavaProposedParallel
open Catalog

def words : List String := ["לימא", "אביי", "ורבא", "בפלוגתא", "דרב", "הונא", "ורב", "יהודה", "קמיפלגי"]

def laterPair : List Nat := [1, 2]
def earlierPair : List Nat := [5, 7]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 2).take 1 = ["ורבא"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 3 = ["לימא", "אביי", "ורבא"] ∧
     (words.drop 4).take 5 = ["דרב", "הונא", "ורב", "יהודה", "קמיפלגי"]) ∧
    (laterPair.all (fun i => earlierPair.all (fun j => i < j)) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 5 = ["בפלוגתא", "דרב", "הונא", "ורב", "יהודה"]) ∧
    (laterPair ++ earlierPair = [1,2,5,7] ∧ words[3]? = some "בפלוגתא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeRavaProposedParallel
