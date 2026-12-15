import VerifiedTalmud.Catalog
/-! 3a:9–11. The first flag marks agreement, the second an act of acquisition. The agreement binds once they performed an act of acquisition. Rav Asi is left unnamed because the catalog’s entries for him are mixed. The first flag marks a yard large enough for compulsory division, the second both partners wanting it. When both want it, they divide. -/
namespace Talmud.BindingDivisionOfASmallYard
open Catalog

def paragraph9 : List String := ["(ל\"א", "וכי", "רצו", "מאי", "הוי", "ליהדר", "ביה", "אמר", "רב", "אסי", "א\"ר", "יוחנן", "בשקנו", "מידו", "כו'"]
def paragraph10 : List String := ["אדאשמעינן", "בשאין", "בה", "דין", "חלוקה", "והוא", "דרצו", "לישמעינן", "ביש", "בה", "דין", "חלוקה", "ואע\"ג", "דלא", "רצו", "אי", "אשמעינן", "ביש", "בה", "דין", "חלוקה", "ואע\"ג", "דלא", "רצו", "הוה", "אמינא", "שאין", "בה", "דין", "חלוקה", "אפילו", "רצו", "נמי", "לא", "קמ\"ל"]
def paragraph11 : List String := ["ומי", "מצית", "אמרת", "הכי", "והא", "קתני", "סיפא", "אימתי", "בזמן", "שאין", "שניהם", "רוצים", "אבל", "בזמן", "ששניהם", "רוצים", "יחלוקו", "מאי", "לאו", "אכותל", "לא", "אמסיפס", "בעלמא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev binding (agreed acquired : Bool) : Bool := agreed && acquired
abbrev divide (divisible bothWant : Bool) : Bool := divisible || bothWant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 2 = ["בשקנו", "מידו"]) ∧
    (binding true true = true ∧ binding true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 62).take 5 = ["אבל", "בזמן", "ששניהם", "רוצים", "יחלוקו"]) ∧
    (divide d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BindingDivisionOfASmallYard
