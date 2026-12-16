import VerifiedTalmud.Catalog
/-! 82a:1–2. Hama bar Ukva assigns this ruling to a visitor. The two entries indicate the Temple location and the Temple source of wood. The resident uses private wood at home in this distinction. Changing status changes both entries together. -/
namespace Talmud.VisitorsAndResidentsInHamasAnswer
open Catalog

def paragraph1 : List String := ["חוזר", "ושורפו", "לפני", "הבירה", "מעצי", "המערכה"]
def paragraph2 : List String := ["רב", "חמא", "בר", "עוקבא", "לא", "קשיא", "כאן", "באכסנאי", "כאן", "בבעל", "הבית"]

def words : List String := paragraph1 ++ paragraph2
abbrev provision120 (guest : Bool) := if guest then (true,true) else (false,false)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 6).take 4 = ["רב", "חמא", "בר", "עוקבא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     (words.drop 0).take 6 = ["חוזר", "ושורפו", "לפני", "הבירה", "מעצי", "המערכה"] ∧
     (words.drop 6).take 8 = ["רב", "חמא", "בר", "עוקבא", "לא", "קשיא", "כאן", "באכסנאי"]) ∧
    (provision120 true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     (words.drop 12).take 5 = ["כאן", "באכסנאי", "כאן", "בבעל", "הבית"]) ∧
    ((provision120 g).1 = (provision120 g).2 ∧ provision120 g ≠ provision120 (!g)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.VisitorsAndResidentsInHamasAnswer
