import VerifiedTalmud.Catalog
/-! 49a:19–21. Number Shabbat 1, the Festival 2 and the New Moon 3. Rav Giddel answers Rabbi Zeira that Rav said it. He does not know whether it ends with a closing blessing, or whether it was Rav Giddel’s own or his teacher’s, so no author is assigned. -/
namespace Talmud.ForgotShabbatInGrace
open Catalog

def paragraph19 : List String := ["יתיב", "רבי", "זירא", "אחורי", "דרב", "גידל", "ויתיב", "רב", "גידל", "קמיה", "דרב", "הונא", "ויתיב", "וקאמר", "טעה", "ולא", "הזכיר", "של", "שבת", "אומר", "ברוך", "שנתן", "שבתות", "למנוחה", "לעמו", "ישראל", "באהבה", "לאות", "ולברית", "ברוך", "מקדש", "השבת", "אמר", "ליה", "מאן", "אמרה", "רב"]
def paragraph20 : List String := ["הדר", "יתיב", "וקאמר", "טעה", "ולא", "הזכיר", "של", "יום", "טוב", "אומר", "ברוך", "שנתן", "ימים", "טובים", "לעמו", "ישראל", "לשמחה", "ולזכרון", "ברוך", "מקדש", "ישראל", "והזמנים", "א\"ל", "מאן", "אמרה", "רב"]
def paragraph21 : List String := ["הדר", "יתיב", "וקאמר", "טעה", "ולא", "הזכיר", "של", "ראש", "חודש", "אומר", "ברוך", "שנתן", "ראשי", "חדשים", "לעמו", "ישראל", "לזכרון", "ולא", "ידענא", "אי", "אמר", "בה", "שמחה", "אי", "לא", "אמר", "בה", "שמחה", "אי", "חתים", "בה", "אי", "לא", "חתים", "בה", "אי", "דידיה", "אי", "דרביה"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev attributedTo (day : Nat) : Option Person := if day = 1 ∨ day = 2 then some «rav» else none
abbrev closes (day : Nat) (known : Bool) : Bool := day < 3 || known

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rav-giddel» then decide ((words.drop 5).take 1 = ["גידל"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 35).take 2 = ["אמרה", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 8 = ["ברוך", "מקדש", "השבת", "אמר", "ליה", "מאן", "אמרה", "רב"]) ∧
    (attributedTo 1 = some «rav» ∧ closes 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 80).take 18 = ["ולא", "ידענא", "אי", "אמר", "בה", "שמחה", "אי", "לא", "אמר", "בה", "שמחה", "אי", "חתים", "בה", "אי", "לא", "חתים", "בה"]) ∧
    (attributedTo 3 = none ∧ closes 3 false = false ∧ attributedTo 2 = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForgotShabbatInGrace
