import VerifiedTalmud.Catalog
/-! 70a:3–5. The first flag selects Ben Tema; the second marks the offering brought with the Paschal lamb. Ben Tema is left unnamed because the catalog cannot settle which Tanna of that name is meant. Rav taught the verse to his son Ḥiyya. The first flag marks the offering of the fourteenth; the second marks the duty of rejoicing rather than the festival offering itself. -/
namespace Talmud.FestivalOfferingWithThePaschalLamb
open Catalog

def paragraph3 : List String := ["ונאכלת", "לשני", "ימים", "וכו':", "מתני'", "דלא", "כבן", "תימא", "דתניא", "בן", "תימא", "אומר", "חגיגה", "הבאה", "עם", "הפסח", "הרי", "היא", "כפסח", "ואינה", "נאכלת", "אלא", "ליום", "ולילה", "וחגיגת", "חמשה", "עשר", "נאכלת", "לשני", "ימים", "ולילה", "אחד"]
def paragraph4 : List String := ["וחגיגת", "ארבעה", "עשר", "יוצא", "בה", "משום", "שמחה", "ואין", "יוצא", "בה", "משום", "חגיגה"]
def paragraph5 : List String := ["מ\"ט", "דבן", "תימא", "כדמתני", "רב", "לחייא", "בריה", "(שמות", "לד,", "כה)", "ולא", "ילין", "לבקר", "זבח", "חג", "הפסח", "זבח", "חג", "זה", "חגיגה", "הפסח", "כמשמעו", "ואמר", "רחמנא", "לא", "ילין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev eatenDays (benTema withPesach : Bool) : Nat := if benTema && withPesach then 1 else 2
abbrev counts (fourteenth forJoy : Bool) : Bool := !fourteenth || forJoy

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 48).take 1 = ["רב"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 49).take 1 = ["לחייא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 16).take 8 = ["הרי", "היא", "כפסח", "ואינה", "נאכלת", "אלא", "ליום", "ולילה"]) ∧
    (eatenDays true true = 1 ∧ eatenDays false true = 2 ∧ eatenDays true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 35).take 9 = ["יוצא", "בה", "משום", "שמחה", "ואין", "יוצא", "בה", "משום", "חגיגה"]) ∧
    (counts true j = true ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.FestivalOfferingWithThePaschalLamb
