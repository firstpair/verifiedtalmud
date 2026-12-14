import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33a:15–16. The paragraph follows Rabbi Shimon ben Elazar’s teaching with the practice of Abaye and Rabbi Zeira. The second flag marks a man from Mata Meḥasya, where the Sages are familiar. Ravina, who sat before Rabbi Yirmeya of Difti, is not linked. -/
namespace Talmud.ElderDetourAndBareHead
open Catalog

def paragraph15 : List String := ["ר'", "שמעון", "בן", "אלעזר", "אומר", "מנין", "לזקן", "שלא", "יטריח", "ת\"ל", "זקן", "ויראת", "אמר", "אביי", "נקטינן", "דאי", "מקיף", "חיי", "אביי", "מקיף", "רבי", "זירא", "מקיף"]
def paragraph16 : List String := ["רבינא", "הוה", "יתיב", "קמיה", "דר'", "ירמיה", "מדיפתי", "חלף", "ההוא", "גברא", "קמיה", "ולא", "מיכסי", "רישא", "אמר", "כמה", "חציף", "הא", "גברא", "א\"ל", "דלמא", "ממתא", "מחסיא", "ניהו", "דגיסי", "בה", "רבנן"]

def words : List String := paragraph15 ++ paragraph16
abbrev detours (p : Person) : Bool := if p = «abaye» then true else if p = «rav-zera» then true else false
abbrev brazen (bareHeaded fromMataMehasya : Bool) := bareHeaded && !fromMataMehasya

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «abaye» then decide ((words.drop 12).take 2 = ["אמר", "אביי"]) else
  if p = «rav-zera» then decide ((words.drop 20).take 3 = ["רבי", "זירא", "מקיף"]) else
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 28).take 2 = ["ירמיה", "מדיפתי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 18).take 5 = ["אביי", "מקיף", "רבי", "זירא", "מקיף"]) ∧
    (detours «abaye» = true ∧ detours «rav-zera» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 38).take 4 = ["כמה", "חציף", "הא", "גברא"] ∧
     (words.drop 43).take 4 = ["דלמא", "ממתא", "מחסיא", "ניהו"]) ∧
    (brazen true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ElderDetourAndBareHead
