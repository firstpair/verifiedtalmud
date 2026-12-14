import VerifiedTalmud.Catalog
/-! 15a:14–16. A false first flag selects Rabbi Yehuda’s view. The second flag records that the reader made the words audible to himself. The Gemara explains the wording of the Mishnah as showing the extent of Rabbi Yose’s position. -/
namespace Talmud.UnheardShemaStrength
open Catalog

def paragraph14 : List String := ["עד", "כאן", "לא", "קאמר", "ר'", "יוסי", "לא", "יצא", "אלא", "גבי", "ק\"ש", "דאורייתא", "אבל", "תרומה", "משום", "ברכה", "הוא", "וברכה", "דרבנן", "ולא", "בברכה", "תליא", "מילתא"]
def paragraph15 : List String := ["וממאי", "דר'", "יוסי", "היא", "דילמא", "ר'", "יהודה", "היא", "ואמר", "גבי", "ק\"ש", "נמי", "דיעבד", "אין", "לכתחלה", "לא", "תדע", "דקתני", "הקורא", "דיעבד", "אין", "לכתחלה", "לא"]
def paragraph16 : List String := ["אמרי", "האי", "דקתני", "הקורא", "להודיעך", "כחו", "דר'", "יוסי", "דאמר", "דיעבד", "נמי", "לא", "דאי", "ר'", "יהודה", "אפי'", "לכתחלה", "נמי", "יצא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev fulfilled (yoseView heard : Bool) := heard || !yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 1 = ["יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 1 = ["יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 4 = ["דילמא", "ר'", "יהודה", "היא"]) ∧
    (fulfilled false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 50).take 8 = ["להודיעך", "כחו", "דר'", "יוסי", "דאמר", "דיעבד", "נמי", "לא"]) ∧
    (fulfilled y false = false ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.UnheardShemaStrength
