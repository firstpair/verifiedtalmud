import VerifiedTalmud.Catalog
/-! 15a:6–9. The school of Ḥizkiya and Rabbi Yosei HaGelili read: and it killed a man or a woman. Flags: a woman victim and the verse that covers her. Ransom is an atonement for a man obligated in mitzvot; one might think it does not concern a woman. The flags mark derivation from the first two verses and a woman’s full obligation. -/
namespace Talmud.WomanEquatedForTheRansom
open Catalog

def paragraph6 : List String := ["דבי", "חזקיה", "ורבי", "יוסי", "הגלילי", "תנא", "אמר", "קרא", "(שמות", "כא,", "כט)", "והמית", "איש", "או", "אשה", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "מיתות", "שבתורה"]
def paragraph7 : List String := ["וצריכי", "דאי", "אשמעינן", "קמייתא", "התם", "הוא", "דחס", "רחמנא", "עלה", "כי", "היכי", "דתהוי", "לה", "כפרה", "אבל", "דינין", "איש", "דבר", "משא", "ומתן", "אין", "אשה", "לא"]
def paragraph8 : List String := ["ואי", "אשמעינן", "דינין", "כי", "היכי", "דתיהוי", "לה", "חיותא", "אבל", "כפרה", "איש", "דבר", "מצוה", "אין", "אשה", "דלאו", "בת", "מצוה", "לא"]
def paragraph9 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "הכא", "משום", "כפרה", "והכא", "משום", "חיותא", "אבל", "לענין", "קטלא", "איש", "דבר", "מצוה", "לשלם", "כופר", "אשה", "לא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev ownerPaysRansom (victimWoman verseCovers : Bool) := !victimWoman || verseCovers
abbrev inferRansom (fromTwoVerses womanObligated : Bool) := fromTwoVerses && womanObligated

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 1).take 1 = ["חזקיה"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 15).take 7 = ["השוה", "הכתוב", "אשה", "לאיש", "לכל", "מיתות", "שבתורה"]) ∧
    (ownerPaysRansom w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (t : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 74).take 10 = ["אבל", "לענין", "קטלא", "איש", "דבר", "מצוה", "לשלם", "כופר", "אשה", "לא"]) ∧
    (inferRansom t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WomanEquatedForTheRansom
