import VerifiedTalmud.Catalog
/-! 13a:13–14. The first flag says the sins listed in Hosea are committed, the second that the generation is that of the flood. Rav Yosef renders the verse as fathering children from their fellows’ wives, sins upon sins. For them even the fish of the sea perish, whereas the flood decreed nothing on the fish. -/
namespace Talmud.AdulterersWhoseSinReachesTheFish
open Catalog

def paragraph13 : List String := ["מאי", "משמע", "כדמתרגם", "רב", "יוסף", "מולדין", "בנין", "מנשי", "חבריהון", "חובין", "על", "חובין", "מוסיפין"]
def paragraph14 : List String := ["וכתיב", "(הושע", "ד,", "ג)", "על", "כן", "תאבל", "הארץ", "ואמלל", "כל", "יושב", "בה", "בחית", "השדה", "ובעוף", "השמים", "וגם", "דגי", "הים", "יאספו", "וגו'", "ואילו", "בדור", "המבול", "לא", "נגזרה", "גזירה", "על", "דגים", "שבים", "שנאמר", "(בראשית", "ז,", "כב)", "מכל", "אשר", "בחרבה", "מתו", "ולא", "דגים", "שבים", "ואילו", "הכא", "אפילו", "דגים", "שבים"]

def words : List String := paragraph13 ++ paragraph14
abbrev decreeReachesFish (sinsListed floodGeneration : Bool) : Bool := sinsListed && !floodGeneration

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 4 = ["מולדין", "בנין", "מנשי", "חבריהון"]) ∧
    (decreeReachesFish s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 34).take 9 = ["ואילו", "בדור", "המבול", "לא", "נגזרה", "גזירה", "על", "דגים", "שבים"]) ∧
    (decreeReachesFish s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AdulterersWhoseSinReachesTheFish
