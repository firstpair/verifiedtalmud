import VerifiedTalmud.Catalog
/-! 38a:7. His prohibition speaks of leaving food ab initio (first flag), his permission of food already left (second flag); he permits only after the fact. The first flag marks a stove swept of coals or covered with ash, the second that food was left on it; his permission concerns the swept or covered stove and his prohibition the other. -/
namespace Talmud.ContradictionsInTheTosefta
open Catalog

def words : List String := ["קשיא", "דר'", "מאיר", "אדר'", "מאיר", "קשיא", "דר'", "יהודה", "אדר'", "יהודה", "דר'", "מאיר", "אדר\"מ", "לא", "קשיא", "הא", "לכתחילה", "הא", "דיעבד", "דר'", "יהודה", "אדר'", "יהודה", "נמי", "לא", "קשיא", "כאן", "בגרופה", "וקטומה", "כאן", "בשאינה", "גרופה", "וקטומה"]

abbrev meirPermits (abInitio : Bool) (afterTheFact : Bool) := !abInitio && afterTheFact
abbrev yehudaPermits (sweptOrCovered leftOnStove : Bool) := sweptOrCovered && leftOnStove

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["דר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 4 = ["הא", "לכתחילה", "הא", "דיעבד"]) ∧
    (meirPermits true d = false ∧ meirPermits false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 3 = ["כאן", "בגרופה", "וקטומה"]) ∧
    (yehudaPermits g true = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ContradictionsInTheTosefta
