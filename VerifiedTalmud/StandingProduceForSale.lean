import VerifiedTalmud.Catalog
/-! 20b:12. For the tree case, Rabbi Yehuda’s additional route requires both the condition and its performance. The disagreement presupposes the tree was standing at sale. Under the same rule for both crops, permission already shared by the two teachers for both sales requires that each crop have been cut beforehand. -/
namespace Talmud.StandingProduceForSale
open Catalog

def words : List String := ["אין", "מוכרין", "להן", "וכו':", "ת\"ר", "מוכרין", "להן", "אילן", "על", "מנת", "לקוץ", "וקוצץ", "דברי", "ר'", "יהודה", "רבי", "מאיר", "אומר", "אין", "מוכרין", "להן", "אלא", "קצוצה", "שחת", "על", "מנת", "לגזוז", "וגוזז", "דברי", "רבי", "יהודה", "ר\"מ", "אומר", "אין", "מוכרין", "להן", "אלא", "גזוזה", "קמה", "על", "מנת", "לקצור", "וקוצר", "דברי", "רבי", "יהודה", "ר'", "מאיר", "אומר", "אין", "מוכרין", "אלא", "קצורה"]

def sale (p : Person) (cut stipulated fulfilled : Bool) := cut || (decide (p = «rabbi-yehudah-b-ilai») && stipulated && fulfilled)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 15).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (c s f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 5 = ["אילן", "על", "מנת", "לקוץ", "וקוצץ"] ∧
     (words.drop 15).take 8 = ["רבי", "מאיר", "אומר", "אין", "מוכרין", "להן", "אלא", "קצוצה"]) ∧
    (sale «rabbi-yehudah-b-ilai» c s f ≠ sale «rabbi-meir» c s f ↔ c = false ∧ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> cases f <;> decide

theorem consequence (x y s f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 5 = ["שחת", "על", "מנת", "לגזוז", "וגוזז"] ∧
     (words.drop 38).take 5 = ["קמה", "על", "מנת", "לקצור", "וקוצר"] ∧
     (words.drop 49).take 4 = ["אין", "מוכרין", "אלא", "קצורה"]) ∧
    ((sale «rabbi-meir» x s f && sale «rabbi-yehudah-b-ilai» x s f && sale «rabbi-meir» y s f && sale «rabbi-yehudah-b-ilai» y s f) = true ↔ x = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> cases s <;> cases f <;> decide

end Talmud.StandingProduceForSale
