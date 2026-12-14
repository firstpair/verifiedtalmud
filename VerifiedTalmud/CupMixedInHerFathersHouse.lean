import VerifiedTalmud.Catalog
/-! 58a:10–11. The first flag marks the betrothal, the second the concern that a hidden defect will void it, as Ulla or Rav Shmuel bar Yehuda says. The first flag marks her father’s house, the second that she may pour a teruma cup for others there. -/
namespace Talmud.CupMixedInHerFathersHouse
open Catalog

def paragraph10 : List String := ["זו", "משנה", "ראשונה", "כו':", "מאי", "טעמא", "אמר", "עולא", "ואיתימא", "רב", "שמואל", "בר", "יהודה", "משום", "סימפון"]
def paragraph11 : List String := ["בשלמא", "לעולא", "קמייתא", "שמא", "ימזגו", "לה", "כוס", "בבית", "אביה", "ובתרייתא", "משום", "סימפון"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayEatTeruma (betrothedToPriest defectConcern : Bool) := betrothedToPriest && !defectConcern
abbrev firstConcern (inFathersHouse servedToOthers : Bool) := inFathersHouse && servedToOthers

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 6).take 3 = ["אמר", "עולא", "ואיתימא"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 9).take 5 = ["רב", "שמואל", "בר", "יהודה", "משום"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 13).take 2 = ["משום", "סימפון"]) ∧
    (mayEatTeruma true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 18).take 6 = ["שמא", "ימזגו", "לה", "כוס", "בבית", "אביה"]) ∧
    (firstConcern true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CupMixedInHerFathersHouse
