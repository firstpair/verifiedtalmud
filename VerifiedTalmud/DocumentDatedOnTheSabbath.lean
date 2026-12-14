import VerifiedTalmud.Catalog
/-! 171a:8–10. The flags select Rabbi Yehuda’s view, say the date was investigated and found exactly on the Sabbath, and say the date falls on the Sabbath or the tenth of Tishrei. Rabbi Yehuda treats it as postdated and valid; Rabbi Yosei invalidates it. If the date was investigated and found to fall exactly on the Sabbath, all agree that the document is postdated and valid. -/
namespace Talmud.DocumentDatedOnTheSabbath
open Catalog

def paragraph8 : List String := ["תנו", "רבנן", "שטר", "שזמנו", "כתוב", "בשבת", "או", "בעשרה", "בתשרי", "שטר", "מאוחר", "הוא", "וכשר", "דברי", "ר'", "יהודה", "רבי", "יוסי", "פוסל", "אמר", "לו", "רבי", "יהודה", "והלא", "מעשה", "בא", "לפניך", "בצפורי", "והכשרת", "אמר", "לו", "כשהכשרתי", "בזה", "הכשרתי"]
def paragraph9 : List String := ["והא", "רבי", "יהודה", "נמי", "בזה", "קאמר"]
def paragraph10 : List String := ["אמר", "רבי", "פדת", "הכל", "מודים", "שאם", "הוזקקנו", "לעונתו", "של", "שטר", "ונמצאת", "עונתו", "מכוונת", "בשבת", "או", "בעשרה", "בתשרי", "ששטר", "מאוחר", "הוא", "וכשר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev valid (yehudaView investigatedExact datedOnSabbath : Bool) : Bool := !datedOnSabbath || yehudaView || investigatedExact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 5 = ["אמר", "לו", "רבי", "יהודה", "והלא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 3 = ["רבי", "יוסי", "פוסל"]) else
  if p = «rabbi-pedat» then decide ((words.drop 40).take 4 = ["אמר", "רבי", "פדת", "הכל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 9).take 10 = ["שטר", "מאוחר", "הוא", "וכשר", "דברי", "ר'", "יהודה", "רבי", "יוסי", "פוסל"]) ∧
    (valid true false true = true ∧ valid false false true = false ∧ valid false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-pedat» = true ∧
     (words.drop 43).take 11 = ["הכל", "מודים", "שאם", "הוזקקנו", "לעונתו", "של", "שטר", "ונמצאת", "עונתו", "מכוונת", "בשבת"]) ∧
    (valid false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DocumentDatedOnTheSabbath
