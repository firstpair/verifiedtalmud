import VerifiedTalmud.Catalog
/-! 104b:8–9. The numbers stand for the gravity of each sin. The flag marks the additional measure found in Jerusalem, in the answer Rava gives in Rabbi Yoḥanan’s name. -/
namespace Talmud.JerusalemAndSodom
open Catalog

def paragraph8 : List String := ["(איכה", "א,", "יב)", "לא", "אליכם", "כל", "עוברי", "דרך", "אמר", "רבא", "אמר", "ר'", "יוחנן", "מכאן", "לקובלנא", "מן", "התורה", "כל", "עוברי", "דרך", "אמר", "רב", "עמרם", "אמר", "רב", "עשאוני", "כעוברי", "על", "דת", "דאילו", "בסדום", "כתיב", "(בראשית", "יט,", "כד)", "וה'", "המטיר", "על", "סדום", "ואילו", "בירושלים", "כתיב", "(איכה", "א,", "יג)", "ממרום", "שלח", "אש", "בעצמותי", "וירדנה", "וגו'", "וכתיב", "(איכה", "ד,", "ו)", "ויגדל", "עון", "בת", "עמי", "מחטאת", "סדום"]
def paragraph9 : List String := ["וכי", "משוא", "פנים", "יש", "בדבר", "אמר", "רבא", "אמר", "ר'", "יוחנן", "מדה", "יתירה", "היתה", "בירושלים", "שלא", "היתה", "בסדום", "דאילו", "בסדום", "כתיב", "(יחזקאל", "טז,", "מט)", "הנה", "זה", "היה", "עון", "סדום", "אחותך", "גאון", "שבעת", "לחם", "ויד", "עני", "ואביון", "לא", "החזיקה", "וגו'", "ואילו", "בירושלים", "כתיב", "(איכה", "ד,", "י)", "ידי", "נשים", "רחמניות", "בשלו", "ילדיהן"]

def words : List String := paragraph8 ++ paragraph9
abbrev favoritism (extraMeasure : Bool) := !extraMeasure

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוחנן"]) else
  if p = «rav-amram» then decide ((words.drop 21).take 2 = ["רב", "עמרם"]) else
  if p = «rav» then decide ((words.drop 20).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (s j : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     (words.drop 55).take 6 = ["ויגדל", "עון", "בת", "עמי", "מחטאת", "סדום"]) ∧
    (s < j → j ≠ s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     (words.drop 71).take 7 = ["מדה", "יתירה", "היתה", "בירושלים", "שלא", "היתה", "בסדום"]) ∧
    (favoritism e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.JerusalemAndSodom
