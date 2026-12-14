import VerifiedTalmud.Catalog
/-! 38a:1–2. Only one who actively cooks intentionally is barred; forgetting a pot is no act. Rabba is taken as Rabba bar Naḥmani. One who cooks unwittingly may eat; one who left the pot may not even when unwitting, lest people use it as a ruse. -/
namespace Talmud.PotForgottenOnTheStove
open Catalog

def paragraph1 : List String := ["שכח", "קדירה", "על", "גבי", "כירה", "ובשלה", "בשבת", "מהו", "אישתיק", "ולא", "א\"ל", "ולא", "מידי", "למחר", "נפק", "דרש", "להו", "המבשל", "בשבת", "בשוגג", "יאכל", "במזיד", "לא", "יאכל", "ולא", "שנא"]
def paragraph2 : List String := ["מאי", "ול\"ש", "רבה", "ורב", "יוסף", "דאמרי", "תרווייהו", "להיתירא", "מבשל", "הוא", "דקא", "עביד", "מעשה", "במזיד", "לא", "יאכל", "אבל", "האי", "דלא", "קא", "עביד", "מעשה", "במזיד", "נמי", "יאכל", "רב", "נחמן", "בר", "יצחק", "אמר", "לאיסורא", "מבשל", "הוא", "דלא", "אתי", "לאיערומי", "בשוגג", "יאכל", "אבל", "האי", "דאתי", "לאיערומי", "בשוגג", "נמי", "לא", "יאכל"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayEatLenient (activelyCooked intentional : Bool) := !(activelyCooked && intentional)
abbrev mayEatStrict (activelyCooked unwitting : Bool) := activelyCooked && unwitting

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 28).take 4 = ["רבה", "ורב", "יוסף", "דאמרי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 2 = ["ורב", "יוסף"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 51).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 17).take 7 = ["המבשל", "בשבת", "בשוגג", "יאכל", "במזיד", "לא", "יאכל"]) ∧
    (mayEatLenient true i = !i ∧ mayEatLenient false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 64).take 8 = ["אבל", "האי", "דאתי", "לאיערומי", "בשוגג", "נמי", "לא", "יאכל"]) ∧
    (mayEatStrict true u = u ∧ mayEatStrict false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PotForgottenOnTheStove
