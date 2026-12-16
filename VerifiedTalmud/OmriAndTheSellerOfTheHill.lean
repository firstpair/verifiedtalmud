import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 102b:8. The answer specifies one city in the land of Israel. The count is attached to the city in the explanation of the kingship. Shemer occurs at the sale and again in the explanation of the name. Samaria appears with the hill and as the city name at the end. -/
namespace Talmud.OmriAndTheSellerOfTheHill
open Catalog

def words : List String := ["א\"ר", "יוחנן", "מפני", "מה", "זכה", "עמרי", "למלכות", "מפני", "שהוסיף", "כרך", "אחד", "בארץ", "ישראל", "שנאמר", "(מלכים", "א", "טז,", "כד)", "ויקן", "את", "ההר", "שמרון", "מאת", "שמר", "בככרים", "כסף", "ויבן", "את", "ההר", "ויקרא", "[את]", "שם", "העיר", "אשר", "בנה", "על", "שם", "שמר", "אדני", "ההר", "שמרון"]

abbrev uses157 (w : String) := (words.filter (· == w)).length

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «omri» then decide ((words.drop 5).take 1 = ["עמרי"]) else
  if p = «shemer-samaria» then decide ((words.drop 23).take 1 = ["שמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «omri» = true ∧
     inPassage «shemer-samaria» = true ∧
     (words.drop 0).take 13 = ["א\"ר", "יוחנן", "מפני", "מה", "זכה", "עמרי", "למלכות", "מפני", "שהוסיף", "כרך", "אחד", "בארץ", "ישראל"]) ∧
    ((words.drop 9).take 4 = ["כרך","אחד","בארץ","ישראל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «omri» = true ∧
     inPassage «shemer-samaria» = true ∧
     (words.drop 22).take 4 = ["מאת", "שמר", "בככרים", "כסף"] ∧
     (words.drop 35).take 6 = ["על", "שם", "שמר", "אדני", "ההר", "שמרון"]) ∧
    (uses157 "שמר" = 2 ∧ uses157 "שמרון" = 2 ∧ words.getLast? = some "שמרון") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OmriAndTheSellerOfTheHill
