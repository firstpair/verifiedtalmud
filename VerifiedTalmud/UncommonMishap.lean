import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 73a:10–12. The second flag marks an uncommon mishap, such as a river being diverted through the land. The seller accepted all mishaps and this one is uncommon. -/
namespace Talmud.UncommonMishap
open Catalog

def paragraph10 : List String := ["ההוא", "גברא", "דזבין", "ארעא", "לחבריה", "קביל", "עליה", "כל", "אונסא", "דמתיליד", "לסוף", "אפיקו", "בה", "נהרא"]
def paragraph11 : List String := ["אתא", "לקמיה", "דרבינא", "א\"ל", "זיל", "שפי", "ליה", "דהא", "קבילת", "עלך", "כל", "אונסא", "דמתיליד", "א\"ל", "רב", "אחא", "בר", "תחליפא", "לרבינא", "אונסא", "דלא", "שכיח", "הוא"]
def paragraph12 : List String := ["איגלגל", "מילתא", "ומטא", "לקמיה", "דרבא", "אמר", "להו", "אונסא", "דלא", "שכיח", "הוא", "איתיביה", "רבינא", "לרבא", "אם", "לא", "אעמוד", "מחולי", "זה", "ונפל", "עליו", "בית", "או", "הכישו", "נחש", "ה\"ז", "גט"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev sellerBears (acceptedAllMishaps uncommon : Bool) := acceptedAllMishaps && !uncommon

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-tahlifa» then decide ((words.drop 29).take 3 = ["אחא", "בר", "תחליפא"]) else
  if p = «rava» then decide ((words.drop 40).take 2 = ["לקמיה", "דרבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-aha-b-tahlifa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 4 = ["אונסא", "דלא", "שכיח", "הוא"]) ∧
    (sellerBears true u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rav-aha-b-tahlifa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 5 = ["איגלגל", "מילתא", "ומטא", "לקמיה", "דרבא"]) ∧
    (sellerBears true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncommonMishap
