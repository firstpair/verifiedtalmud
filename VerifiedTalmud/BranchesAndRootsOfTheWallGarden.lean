import VerifiedTalmud.Catalog
/-! 118b:13–14. The first flag marks growth from the root, the second Rabbi Meir’s view that the branches follow the root. Everyone agrees that what grows from the root belongs to the owner of the ground. With the flags as above: Rabbi Meir gives shoots from trunk and roots to the owner of the ground; Rabbi Yehuda gives shoots from the trunk to the owner of the tree. -/
namespace Talmud.BranchesAndRootsOfTheWallGarden
open Catalog

def paragraph13 : List String := ["גמ׳", "אמר", "רבא", "בעיקרו", "כולי", "עלמא", "לא", "פליגי", "דעליון", "הוי", "כי", "פליגי", "בנופו", "ר\"מ", "סבר", "שדי", "נופו", "בתר", "עיקרו", "ור'", "יהודה", "סבר", "לא", "אמרינן", "שדי", "נופו", "בתר", "עיקרו"]
def paragraph14 : List String := ["ואזדא", "לטעמייהו", "דתניא", "היוצא", "מן", "הגזע", "ומן", "השרשין", "הרי", "אלו", "של", "בעל", "הקרקע", "דברי", "ר'", "מאיר", "ר'", "יהודה", "אומר", "מן", "הגזע", "של", "בעל", "האילן", "ומן", "השרשין", "של", "בעל", "הקרקע"]

def words : List String := paragraph13 ++ paragraph14
abbrev ownerOfGround (fromRoots meirView : Bool) := fromRoots || meirView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 3 = ["אמר", "רבא", "בעיקרו"]) else
  if p = «rabbi-meir» then decide ((words.drop 41).take 3 = ["דברי", "ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 44).take 4 = ["ר'", "יהודה", "אומר", "מן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["בעיקרו", "כולי", "עלמא", "לא", "פליגי"]) ∧
    (ownerOfGround true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 8 = ["ר'", "יהודה", "אומר", "מן", "הגזע", "של", "בעל", "האילן"]) ∧
    (ownerOfGround false true = true ∧ ownerOfGround false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BranchesAndRootsOfTheWallGarden
