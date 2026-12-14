import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 110a:11. The flag records that he is a king. Rav Yosef reports this from Yosef the demon. On the second version a king does as he pleases, so his kingship is a reason for concern. The two versions always disagree. -/
namespace Talmud.KingOfDemonsOverPairs
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "אמר", "לי", "יוסף", "שידא", "אשמדאי", "מלכא", "דשידי", "ממונה", "הוא", "אכולהו", "זוגי", "ומלכא", "לא", "איקרי", "מזיק", "איכא", "דאמרי", "לה", "להאי", "גיסא", "אדרבה", "מלכא", "[רתחנא", "הוא]", "מאי", "דבעי", "עביד", "שהמלך", "פורץ", "גדר", "לעשות", "לו", "דרך", "ואין", "מוחין", "בידו"]

abbrev harmsFirst (isKing : Bool) := !isKing
abbrev harmsSecond (isKing : Bool) := isKing

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «yosef-the-demon» then decide ((words.drop 5).take 2 = ["יוסף", "שידא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «yosef-the-demon» = true ∧
     (words.drop 7).take 11 = ["אשמדאי", "מלכא", "דשידי", "ממונה", "הוא", "אכולהו", "זוגי", "ומלכא", "לא", "איקרי", "מזיק"]) ∧
    (harmsFirst k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «yosef-the-demon» = true ∧
     (words.drop 23).take 2 = ["אדרבה", "מלכא"] ∧
     (words.drop 27).take 12 = ["מאי", "דבעי", "עביד", "שהמלך", "פורץ", "גדר", "לעשות", "לו", "דרך", "ואין", "מוחין", "בידו"]) ∧
    (harmsSecond k ≠ harmsFirst k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KingOfDemonsOverPairs
