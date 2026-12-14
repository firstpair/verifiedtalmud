import VerifiedTalmud.Catalog
/-! 54a:4–6. A true first flag reads "dry" as dry of everything. A false first flag reads it as dry of oil only. The dispute is located in the meaning of "dry". -/
namespace Talmud.SinnersMealOffering
open Catalog

def paragraph4 : List String := ["א\"ר", "אילא", "אין", "לך", "הקשה", "לקמיצה", "יותר", "ממנחת", "חוטא", "רב", "יצחק", "בר", "אבדימי", "אמר", "מנחת", "חוטא", "מגבלה", "במים", "וכשרה"]
def paragraph5 : List String := ["לימא", "בהא", "קא", "מיפלגי", "דמר", "סבר", "כמות", "שהן", "משערינן", "ומר", "סבר", "לכמות", "שהיו", "משערינן"]
def paragraph6 : List String := ["לא", "דכולי", "עלמא", "כמות", "שהן", "משערינן", "ובהא", "קא", "מיפלגי", "דמר", "סבר", "מאי", "חריבה", "חריבה", "משמן", "ומר", "סבר", "חריבה", "מכל", "דבר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fit (dryOfAll water : Bool) := !(dryOfAll && water)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 1).take 1 = ["אילא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 10).take 3 = ["יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (a w : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 14).take 5 = ["מנחת", "חוטא", "מגבלה", "במים", "וכשרה"]) ∧
    (fit a w = false ↔ a = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 42).take 11 = ["דמר", "סבר", "מאי", "חריבה", "חריבה", "משמן", "ומר", "סבר", "חריבה", "מכל", "דבר"]) ∧
    (fit a false = fit b false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SinnersMealOffering
