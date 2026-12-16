import VerifiedTalmud.Catalog
/-! 37b:1. Rava’s argument begins on 37a. An accidental fall fails the intention requirement whether or not using a tube can count as taking. Hold the remaining requirements fixed. If the tube is an intermediary, accepting deliberate pouring requires counting mediated taking. The Gemara presents this as an inference. -/
namespace Talmud.PouringTheAshesFromTheTube
open Catalog

def words : List String := ["הא", "הפילו", "הוא", "כשר", "אמאי", "(במדבר", "יט,", "יז)", "ולקחו", "ונתן", "אמר", "רחמנא", "אלא", "לאו", "שמע", "מינה", "לקיחה", "ע\"י", "דבר", "אחר", "שמה", "לקיחה"]

abbrev taking913 (intentional direct indirectCounts : Bool) := intentional && (direct || indirectCounts)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 4 = ["אלא", "לאו", "שמע", "מינה"]) else
  false

theorem textualCase (counts : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["הא", "הפילו", "הוא", "כשר"]) ∧
    (taking913 false false counts = false) := by
  refine ⟨by decide, ?_⟩
  cases counts <;> decide

theorem consequence (counts : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 10 = ["אלא", "לאו", "שמע", "מינה", "לקיחה", "ע\"י", "דבר", "אחר", "שמה", "לקיחה"]) ∧
    (taking913 true false counts = true ↔ counts = true) := by
  refine ⟨by decide, ?_⟩
  cases counts <;> decide

end Talmud.PouringTheAshesFromTheTube
