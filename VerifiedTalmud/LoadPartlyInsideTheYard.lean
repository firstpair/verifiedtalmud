import VerifiedTalmud.Catalog
/-! 20a:5–7. The flags mark that the food was on the injured party’s property and that the animal ate it. Food inside makes him liable; food outside, in the public domain, does not. Rabbi Zeira had asked about food that rolled out. The flags mark a long stalk of fodder and that the animal pulled it toward itself. Then the whole stalk was eaten where the animal stood. -/
namespace Talmud.LoadPartlyInsideTheYard
open Catalog

def paragraph5 : List String := ["בעי", "ר'", "זירא", "מתגלגל", "מהו", "היכי", "דמי", "כגון", "דקיימא", "עמיר", "ברשות", "היחיד", "וקא", "מתגלגל", "ואתי", "מרשות", "היחיד", "לרה\"ר", "מאי"]
def paragraph6 : List String := ["ת\"ש", "דתני", "רבי", "חייא", "משוי", "מקצתו", "בפנים", "ומקצתו", "בחוץ", "אכלה", "בפנים", "חייבת", "אכלה", "בחוץ", "פטורה", "מאי", "לאו", "מתגלגל", "ואתי", "לא", "אימא", "אכלה", "על", "מה", "שבפנים", "חייבת", "על", "מה", "שבחוץ", "פטורה"]
def paragraph7 : List String := ["איבעית", "אימא", "כי", "קאמר", "רבי", "חייא", "בפתילה", "דאספסתא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev paysForEating (onOwnersProperty eaten : Bool) : Bool := onOwnersProperty && eaten
abbrev stalkPulled (longStalk pulledIn : Bool) : Bool := longStalk && pulledIn

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 4 = ["בעי", "ר'", "זירא", "מתגלגל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 20).take 4 = ["דתני", "רבי", "חייא", "משוי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 28).take 6 = ["אכלה", "בפנים", "חייבת", "אכלה", "בחוץ", "פטורה"]) ∧
    (paysForEating true true = true ∧ paysForEating false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 55).take 2 = ["בפתילה", "דאספסתא"]) ∧
    (stalkPulled true true = true ∧ stalkPulled false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LoadPartlyInsideTheYard
