import VerifiedTalmud.Catalog
/-! 18b:14–15. If she is fit for him she will not go elsewhere. The first flag marks that she is destined for him. Count the Torah, the Prophets and the Writings. The verse from the Torah quotes Laban and Bethuel. -/
namespace Talmud.WifeFromHeaven
open Catalog

def paragraph14 : List String := ["כי", "הא", "דרבא", "שמעיה", "לההוא", "גברא", "דבעי", "רחמי", "ואמר", "תזדמן", "לי", "פלניתא", "א\"ל", "לא", "תיבעי", "רחמי", "הכי", "אי", "חזיא", "לך", "לא", "אזלא", "מינך", "ואי", "לא", "כפרת", "בה'", "בתר", "הכי", "שמעיה", "דקאמר", "או", "איהו", "לימות", "מקמה", "או", "איהי", "תמות", "מקמיה", "א\"ל", "לאו", "אמינא", "לך", "לא", "תיבעי", "עלה", "דמילתא"]
def paragraph15 : List String := ["הכי", "אמר", "רב", "משום", "רבי", "ראובן", "בן", "אצטרובילי", "מן", "התורה", "ומן", "הנביאים", "ומן", "הכתובים", "מה'", "אשה", "לאיש", "מן", "התורה", "דכתיב", "(בראשית", "כד,", "נ)", "ויען", "לבן", "ובתואל", "ויאמרו", "מה'", "יצא", "הדבר", "מן", "הנביאים", "דכתיב", "(שופטים", "יד,", "ד)", "ואביו", "ואמו", "לא", "ידעו", "כי", "מה'", "היא", "מן", "הכתובים", "דכתיב", "(משלי", "יט,", "יד)", "בית", "והון", "נחלת", "אבות", "ומה'", "אשה", "משכלת"]

def words : List String := paragraph14 ++ paragraph15
abbrev obtains (destined prayed : Bool) := destined

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["דרבא", "שמעיה"]) else
  if p = «rav» then decide ((words.drop 47).take 4 = ["הכי", "אמר", "רב", "משום"]) else
  if p = «rabbi-reuven-b-itztrobeli» then decide ((words.drop 52).take 3 = ["ראובן", "בן", "אצטרובילי"]) else
  if p = «laban» then decide ((words.drop 70).take 2 = ["ויען", "לבן"]) else
  if p = «betuel» then decide ((words.drop 72).take 1 = ["ובתואל"]) else
  false

theorem textualCase (d p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-reuven-b-itztrobeli» = true ∧
     inPassage «laban» = true ∧
     inPassage «betuel» = true ∧
     (words.drop 17).take 6 = ["אי", "חזיא", "לך", "לא", "אזלא", "מינך"]) ∧
    (obtains d p = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-reuven-b-itztrobeli» = true ∧
     inPassage «laban» = true ∧
     inPassage «betuel» = true ∧
     (words.drop 55).take 6 = ["מן", "התורה", "ומן", "הנביאים", "ומן", "הכתובים"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WifeFromHeaven
