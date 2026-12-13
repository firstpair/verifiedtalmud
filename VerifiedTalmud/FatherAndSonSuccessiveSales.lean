import VerifiedTalmud.Catalog
/-! 88b:2. The mishnah cited by Rabbi Yirmeya bar Abba makes the father’s purchaser effective during the father’s lifetime. In the ordinary succession case, the son’s purchaser takes possession only afterward. With succession as described and the son surviving, neither seller alone can confer possession both before and after the father’s death. The buyer’s periods are complementary. -/
namespace Talmud.FatherAndSonSuccessiveSales
open Catalog

def words : List String := ["אמרוה", "קמיה", "דרבי", "ירמיה", "בר", "אבא", "אמר", "להו", "אנא", "מתניתא", "ידענא", "דתנן", "הכותב", "נכסיו", "לבנו", "לאחר", "מותו", "הבן", "אינו", "יכול", "למכור", "מפני", "שהן", "ברשות", "האב", "והאב", "אינו", "יכול", "למכור", "מפני", "שהן", "כתובין", "לבן", "מכר", "האב", "מכורים", "עד", "שימות", "מכר", "הבן", "אין", "לו", "ללוקח", "עד", "שימות", "האב"]

def possession (fromFather afterDeath : Bool) := fromFather != afterDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 3).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 33).take 5 = ["מכר", "האב", "מכורים", "עד", "שימות"] ∧
     (words.drop 38).take 8 = ["מכר", "הבן", "אין", "לו", "ללוקח", "עד", "שימות", "האב"]) ∧
    (possession true t = (!t) ∧ possession false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 17).take 8 = ["הבן", "אינו", "יכול", "למכור", "מפני", "שהן", "ברשות", "האב"] ∧
     (words.drop 25).take 8 = ["והאב", "אינו", "יכול", "למכור", "מפני", "שהן", "כתובין", "לבן"]) ∧
    (possession p false ≠ possession p true ∧ (possession p false || possession p true) = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FatherAndSonSuccessiveSales
