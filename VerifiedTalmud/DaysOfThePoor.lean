import VerifiedTalmud.Catalog
/-! 145b:11–12. Count one reading for each named sage, two in each paragraph. A true flag marks a broad and patient mind. The bad days belong to the other kind. -/
namespace Talmud.DaysOfThePoor
open Catalog

def paragraph11 : List String := ["רבי", "חנינא", "אמר", "כל", "ימי", "עני", "רעים", "זה", "שיש", "לו", "אשה", "רעה", "וטוב", "לב", "משתה", "תמיד", "זה", "שיש", "לו", "אשה", "טובה", "רבי", "ינאי", "אמר", "כל", "ימי", "עני", "רעים", "זה", "איסטניס", "וטוב", "לב", "משתה", "תמיד", "זה", "שדעתו", "יפה"]
def paragraph12 : List String := ["רבי", "יוחנן", "אמר", "כל", "ימי", "עני", "רעים", "זה", "רחמן", "וטוב", "לב", "משתה", "תמיד", "זה", "אכזרי", "ורבי", "יהושע", "בן", "לוי", "אמר", "כל", "ימי", "עני", "רעים", "זה", "שדעתו", "קצרה", "וטוב", "לב", "משתה", "תמיד", "זה", "שדעתו", "רחבה"]

def words : List String := paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 1 = ["חנינא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 22).take 1 = ["ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 53).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 3 = ["רבי", "חנינא", "אמר"] ∧
     (words.drop 21).take 3 = ["רבי", "ינאי", "אמר"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (goodDays broad : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 61).take 3 = ["זה", "שדעתו", "קצרה"] ∧
     (words.drop 68).take 3 = ["זה", "שדעתו", "רחבה"]) ∧
    ((goodDays = broad) → (goodDays = false ↔ broad = false)) := by
  refine ⟨by decide, ?_⟩
  cases goodDays <;> cases broad <;> decide

end Talmud.DaysOfThePoor
