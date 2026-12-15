import VerifiedTalmud.Catalog
/-! 63a:11. Once “all” amplifies, ox, donkey and sheep each exclude one category: land, slaves and documents. The first flag marks land, the second an item with distinguishing marks. “Garment” excludes an item that is not distinctive, so there is no double payment for it. The verse’s last phrase is used for Rabbi Ḥiyya bar Abba’s teaching in the name of Rabbi Yoḥanan about one who claims theft. -/
namespace Talmud.DetailsExcludingLandSlavesAndDocuments
open Catalog

def words : List String := ["השתא", "דאמרת", "כל", "ריבויא", "כל", "הני", "פרטי", "למה", "לי", "חד", "למעוטי", "קרקע", "וחד", "למעוטי", "עבדים", "וחד", "למעוטי", "שטרות", "שלמה", "למעוטי", "דבר", "שאינו", "מסויים", "על", "כל", "אבידה", "לכדר'", "חייא", "בר", "אבא", "דאמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "הטוען", "טענת", "גנב"]

abbrev excludedByDetails : List String := ["land", "slaves", "documents"]
abbrev doublePayment (land distinctive : Bool) : Bool := !land && distinctive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 27).take 4 = ["חייא", "בר", "אבא", "דאמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 2 = ["יוחנן", "הטוען"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 9 = ["חד", "למעוטי", "קרקע", "וחד", "למעוטי", "עבדים", "וחד", "למעוטי", "שטרות"]) ∧
    (excludedByDetails.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 5 = ["שלמה", "למעוטי", "דבר", "שאינו", "מסויים"]) ∧
    (doublePayment l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DetailsExcludingLandSlavesAndDocuments
