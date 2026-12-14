import VerifiedTalmud.Catalog
/-! 52a:1–2. The proposed argument needs both the preference for Rabbi Yehuda and the applicability of the dispute to the designated place. Failure of the joint rationale is compatible with retaining either one of the two premises alone. The text reports a retraction. -/
namespace Talmud.AbayeRestingPlaceRetraction
open Catalog

def paragraph1 : List String := ["אמר", "תהא", "שביתתי", "בצינתא", "א\"ל", "אביי", "מאי", "דעתיך", "ר\"מ", "ורבי", "יהודה", "הלכה", "כרבי", "יהודה", "ואמר", "רב", "חסדא", "מחלוקת", "במקום", "פלוני"]
def paragraph2 : List String := ["והא", "ר\"נ", "ותניא", "כוותיה", "א\"ל", "הדרי", "בי"]

def words : List String := paragraph1 ++ paragraph2
abbrev initialArgument (preference applies : Bool) := preference && applies

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  if p = «rav-chisda» then decide ((words.drop 16).take 1 = ["חסדא"]) else
  if p = «rabbi-meir» then decide ((words.drop 8).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 2 = ["א\"ל", "אביי"] ∧
     (words.drop 8).take 6 = ["ר\"מ", "ורבי", "יהודה", "הלכה", "כרבי", "יהודה"] ∧
     (words.drop 14).take 6 = ["ואמר", "רב", "חסדא", "מחלוקת", "במקום", "פלוני"]) ∧
    (initialArgument true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 7 = ["והא", "ר\"נ", "ותניא", "כוותיה", "א\"ל", "הדרי", "בי"]) ∧
    (initialArgument b (!b) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AbayeRestingPlaceRetraction
