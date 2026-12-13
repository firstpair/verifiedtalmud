import VerifiedTalmud.Catalog
/-! 18a:13. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TeradyonAndTheExecutioner
open Catalog

def words : List String := ["יצאה", "בת", "קול", "ואמרה", "רבי", "חנינא", "בן", "תרדיון", "וקלצטונירי", "מזומנין", "הן", "לחיי", "העולם", "הבא", "בכה", "רבי", "ואמר", "יש", "קונה", "עולמו", "בשעה", "אחת", "ויש", "קונה", "עולמו", "בכמה", "שנים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-hananyah-b-teradyon» then atWords ["רבי", "חנינא", "בן", "תרדיון"] else
  if p = «rabi» then atWords ["בכה", "רבי"] else
  []

theorem premise :
    witness «rabbi-hananyah-b-teradyon» = [4] ∧
    atWords ["יצאה", "בת", "קול", "ואמרה"] = [0] ∧
    atWords ["וקלצטונירי", "מזומנין", "הן", "לחיי", "העולם", "הבא"] = [8] := by decide

theorem analysis :
    witness «rabbi-hananyah-b-teradyon» = [4] ∧
    witness «rabi» = [14] ∧
    atWords ["קונה", "עולמו"] = [18, 23] ∧
    atWords ["בשעה", "אחת"] = [20] ∧
    atWords ["בכמה", "שנים"] = [25] := by decide

end Talmud.TeradyonAndTheExecutioner
