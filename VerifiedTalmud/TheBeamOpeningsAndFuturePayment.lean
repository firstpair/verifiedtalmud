import VerifiedTalmud.Catalog
/-! 6a:9. Compare payment already made with preparation for later payment. Both can explain even the finished openings in Rav Huna’s example. In this two-explanation model anticipation means preparing for future use to avoid damaging the wall later. -/
namespace Talmud.TheBeamOpeningsAndFuturePayment
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בי", "כוי", "לא", "הוי", "חזקה", "ואע\"ג", "דעבד", "ליה", "הימלטי", "דא\"ל", "אמינא", "לכי", "פייסת", "לי", "לא", "ליתרע", "אשיתאי"]

abbrev consistent (paid anticipates openings : Bool) := !openings || paid || anticipates

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "הונא", "בי", "כוי", "לא", "הוי", "חזקה"] ∧
     (words.drop 8).take 4 = ["ואע\"ג", "דעבד", "ליה", "הימלטי"]) ∧
    (consistent true false true = true ∧ consistent false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 13).take 7 = ["אמינא", "לכי", "פייסת", "לי", "לא", "ליתרע", "אשיתאי"]) ∧
    (consistent false a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheBeamOpeningsAndFuturePayment
