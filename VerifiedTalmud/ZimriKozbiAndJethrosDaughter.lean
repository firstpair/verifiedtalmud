import VerifiedTalmud.Catalog
/-! 82a:11–12. Twenty-four thousand, matching those who died in the plague. If Kozbi is forbidden, Jethro’s daughter should have been forbidden too; forbidding one while the other was permitted is inconsistent. -/
namespace Talmud.ZimriKozbiAndJethrosDaughter
open Catalog

def paragraph11 : List String := ["(במדבר", "כה,", "ה)", "ויאמר", "משה", "אל", "שופטי", "ישראל", "וגו'", "הלך", "שבטו", "של", "שמעון", "אצל", "זמרי", "בן", "סלוא", "אמרו", "לו", "הן", "דנין", "דיני", "נפשות", "ואתה", "יושב", "ושותק", "מה", "עשה", "עמד", "וקיבץ", "כ\"ד", "אלף", "מישראל", "והלך", "אצל", "כזבי", "אמר", "לה", "השמיעי", "לי", "אמרה", "לו", "בת", "מלך", "אני", "וכן", "צוה", "לי", "אבי", "לא", "תשמעי", "אלא", "לגדול", "שבהם", "אמר", "לה", "אף", "הוא", "נשיא", "שבט", "הוא", "ולא", "עוד", "אלא", "שהוא", "גדול", "ממנו", "שהוא", "שני", "לבטן", "והוא", "שלישי", "לבטן"]
def paragraph12 : List String := ["תפשה", "בבלוריתה", "והביאה", "אצל", "משה", "אמר", "לו", "בן", "עמרם", "זו", "אסורה", "או", "מותרת", "ואם", "תאמר", "אסורה", "בת", "יתרו", "מי", "התירה", "לך", "נתעלמה", "ממנו", "הלכה", "געו", "כולם", "בבכיה", "והיינו", "דכתיב", "(במדבר", "כה,", "ו)", "והמה", "בוכים", "פתח", "אהל", "מועד", "וכתיב", "(במדבר", "כה,", "ז)", "וירא", "פנחס", "בן", "אלעזר"]

def words : List String := paragraph11 ++ paragraph12
abbrev consistent (forbidsKozbi permittedZipporah : Bool) := !(forbidsKozbi && permittedZipporah)

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 76).take 2 = ["אצל", "משה"]) else
  if p = «zimri» then decide ((words.drop 14).take 3 = ["זמרי", "בן", "סלוא"]) else
  if p = «cozbi» then decide ((words.drop 35).take 1 = ["כזבי"]) else
  if p = «pinchas» then decide ((words.drop 115).take 3 = ["פנחס", "בן", "אלעזר"]) else
  if p = «yitro» then decide ((words.drop 89).take 2 = ["בת", "יתרו"]) else
  if p = «amram» then decide ((words.drop 80).take 2 = ["בן", "עמרם"]) else
  false

theorem textualCase (thousands : Nat) :
    (inPassage «moses» = true ∧
     inPassage «zimri» = true ∧
     inPassage «cozbi» = true ∧
     inPassage «pinchas» = true ∧
     inPassage «yitro» = true ∧
     inPassage «amram» = true ∧
     (words.drop 29).take 4 = ["וקיבץ", "כ\"ד", "אלף", "מישראל"]) ∧
    (thousands = 24 → thousands * 1000 = 24000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «moses» = true ∧
     inPassage «zimri» = true ∧
     inPassage «cozbi» = true ∧
     inPassage «pinchas» = true ∧
     inPassage «yitro» = true ∧
     inPassage «amram» = true ∧
     (words.drop 86).take 8 = ["ואם", "תאמר", "אסורה", "בת", "יתרו", "מי", "התירה", "לך"]) ∧
    (consistent true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ZimriKozbiAndJethrosDaughter
