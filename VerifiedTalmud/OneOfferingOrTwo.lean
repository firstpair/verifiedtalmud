import VerifiedTalmud.Catalog
/-! 40a:13–14. One might have said a single offering suffices, as with Yehuda and Ḥizkiyya, the sons of Rabbi Ḥiyya; the verse teaches one for each. It does not open the womb, so it is not consecrated, as with a firstborn. Rabbi Shimon of this Mishna is taken as bar Yoḥai. -/
namespace Talmud.OneOfferingOrTwo
open Catalog

def paragraph13 : List String := ["סד\"א", "בתרי", "עיבורי", "(דחד", "הוי", "נפל)", "אבל", "בחד", "עבורא", "כגון", "יהודה", "וחזקיה", "בני", "ר'", "חייא", "אימר", "בחד", "קרבן", "סגי", "לה", "קמ\"ל"]
def paragraph14 : List String := ["א\"ר", "יוחנן", "ומודה", "רבי", "שמעון", "בקדשים", "שאינו", "קדוש", "מאי", "טעמא", "גמר", "לידה", "לידה", "מבכור", "מה", "התם", "פטר", "רחם", "אף", "כאן", "פטר", "רחם"]

def words : List String := paragraph13 ++ paragraph14
abbrev offerings (births : Nat) (onePerBirth : Bool) : Nat := if onePerBirth then births else 1
abbrev consecrated (opensWomb dedicated : Bool) : Bool := opensWomb && dedicated

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((words.drop 9).take 3 = ["כגון", "יהודה", "וחזקיה"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 11).take 2 = ["וחזקיה", "בני"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 12).take 3 = ["בני", "ר'", "חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 2 = ["יוחנן", "ומודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 4 = ["ומודה", "רבי", "שמעון", "בקדשים"]) else
  false

theorem textualCase  :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 6 = ["בחד", "עבורא", "כגון", "יהודה", "וחזקיה", "בני"]) ∧
    (offerings 2 true = 2 ∧ offerings 2 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 35).take 8 = ["מה", "התם", "פטר", "רחם", "אף", "כאן", "פטר", "רחם"]) ∧
    (consecrated false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OneOfferingOrTwo
