import VerifiedTalmud.Catalog
/-! 95b:13–15. Code the general blessing as zero and the blessing over wine as one. Rav Zevid names the poor wine sold on street corners. -/
namespace Talmud.SouredWineBlessing
open Catalog

def paragraph13 : List String := ["מיתיבי", "על", "הפת", "שעפשה", "ועל", "היין", "שהקרים", "ועל", "תבשיל", "שעברה", "צורתו", "אומר", "שהכל", "נהיה", "בדברו"]
def paragraph14 : List String := ["אמר", "רב", "זביד", "מודה", "רב", "יהודה", "בפורצמא", "דמיזדבן", "אקרנתא"]
def paragraph15 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "הא", "רב", "יהודה", "הא", "רב", "חסדא", "מר", "כמאן", "סבירא", "ליה", "א\"ל", "מתניתא", "ידענא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev blessing (spoiled : Bool) : Nat := if spoiled then 0 else 1
abbrev wineForYehuda (soldAtCorners : Bool) := !soldAtCorners

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 15).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 3 = ["מודה", "רב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 26).take 2 = ["לרב", "יוסף"]) else
  if p = «rav-chisda» then decide ((words.drop 33).take 1 = ["חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 4 = ["אומר", "שהכל", "נהיה", "בדברו"]) ∧
    (blessing s = 0 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 18).take 6 = ["מודה", "רב", "יהודה", "בפורצמא", "דמיזדבן", "אקרנתא"]) ∧
    (wineForYehuda c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SouredWineBlessing
