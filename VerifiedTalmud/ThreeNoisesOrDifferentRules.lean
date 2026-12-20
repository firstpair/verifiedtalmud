import VerifiedTalmud.Catalog
/-! 18b:18. Rami bar Yeḥezkel reports full damages for the rooster and Rav Yosef half for the horse and donkey. On the proposed repeated-act interpretation, vary recognition of forewarning for indirect damage. On the next page the alternative uses a single incident under Sumakhos and the Rabbis. Both explanations can produce the same full and half awards. -/
namespace Talmud.ThreeNoisesOrDifferentRules
open Catalog

def words : List String := ["מאי", "לאו", "כגון", "דעבד", "תלתא", "זימני"]
def context18bp17 : List String := ["תא", "שמע", "דתני", "רמי", "בר", "יחזקאל", "תרנגול", "שהושיט", "ראשו", "לאויר", "כלי", "זכוכית", "ותקע", "בו", "ושברו", "משלם", "נזק", "שלם", "ואמר", "רב", "יוסף", "אמרי", "בי", "רב", "סוס", "שצנף", "וחמור", "שנער", "ושיבר", "את", "הכלים", "משלם", "חצי", "נזק"]
def context19ap2 : List String := ["לא", "בחד", "זמנא", "ובפלוגתא", "דסומכוס", "ורבנן", "קמיפלגי", "והא", "משונה", "הוא", "דאית", "ביה", "בזרני"]
def context19ap1 : List String := ["ובהא", "קמיפלגי", "מר", "סבר", "יש", "העדאה", "ומר", "סבר", "אין", "העדאה"]


def units (sumakhos afterThree recognizes : Bool) : Nat :=
  if sumakhos || (afterThree && recognizes) then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rami-b-yechezkel» then decide ((context18bp17.drop 3).take 3 = ["רמי", "בר", "יחזקאל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context18bp17.drop 18).take 3 = ["ואמר", "רב", "יוסף"]) else
  if p = «sumkhos» then decide ((context19ap2.drop 4).take 1 = ["דסומכוס"]) else
  false

theorem repetition (repeated : Bool) :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 6 = ["מאי", "לאו", "כגון", "דעבד", "תלתא", "זימני"]) ∧
    ((units false repeated true ≠ units false repeated false ↔ repeated = true)) := by
  refine ⟨by decide, ?_⟩
  cases repeated <;> decide

theorem alternative :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «sumkhos» = true ∧
     (context19ap1.drop 2).take 8 = ["מר", "סבר", "יש", "העדאה", "ומר", "סבר", "אין", "העדאה"] ∧
     (words.drop 3).take 3 = ["דעבד", "תלתא", "זימני"]) ∧
    (units true false false = units false true true ∧ units false false false = units false true false ∧ units true false false ≠ units false false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeNoisesOrDifferentRules
