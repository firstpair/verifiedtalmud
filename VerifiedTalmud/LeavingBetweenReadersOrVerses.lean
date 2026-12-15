import VerifiedTalmud.Catalog
/-! 8a:26–28. He went out between one reader and the next; flags: the break is between readers, the reading is under way (leaving when no reading is under way is not in question). Rav Pappa asked about leaving between verses and the question stands unresolved (teiku), so only the break between readers is settled. -/
namespace Talmud.LeavingBetweenReadersOrVerses
open Catalog

def paragraph26 : List String := ["רבי", "אבהו", "נפיק", "בין", "גברא", "לגברא."]
def paragraph27 : List String := ["בעי", "רב", "פפא", "בין", "פסוקא", "לפסוקא", "מהו"]
def paragraph28 : List String := ["תיקו"]

def words : List String := paragraph26 ++ paragraph27 ++ paragraph28
abbrev mayLeave (betweenReaders duringReading : Bool) : Bool := betweenReaders || !duringReading
abbrev settled (betweenReaders : Bool) : Bool := betweenReaders

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רבי", "אבהו"]) else
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["רבי", "אבהו", "נפיק", "בין", "גברא"]) ∧
    (mayLeave true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 6).take 7 = ["בעי", "רב", "פפא", "בין", "פסוקא", "לפסוקא", "מהו"]) ∧
    (settled false = false ∧ settled true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavingBetweenReadersOrVerses
