import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 48a:16. A true flag means there is song in the house. The saying pairs it with ruin at the threshold. Rav’s statement about the ear that listens to song is cited beside it and is not modeled separately. -/
namespace Talmud.SongInTheHouse
open Catalog

def words : List String := ["אמר", "רב", "אודנא", "דשמעא", "זמרא", "תעקר", "אמר", "רבא", "זמרא", "בביתא", "חורבא", "בסיפא", "שנאמר", "(צפניה", "ב,", "יד)", "קול", "ישורר", "בחלון", "חרב", "בסף", "כי", "ארזה", "ערה"]

abbrev ruin (song : Bool) := song

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אודנא"]) else
  if p = «rava» then decide ((words.drop 6).take 3 = ["אמר", "רבא", "זמרא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zephaniah» then decide ((words.drop 13).take 1 = ["(צפניה"]) else
  false

theorem textualCase (s : Bool) :
    (participant «zephaniah» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["זמרא", "בביתא", "חורבא", "בסיפא"]) ∧
    (ruin s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (participant «zephaniah» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["אודנא", "דשמעא", "זמרא", "תעקר"]) ∧
    (ruin false = false ∧ ruin s = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SongInTheHouse
