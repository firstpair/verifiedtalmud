import VerifiedTalmud.Catalog
/-! 35b:25–26. The first coordinate recognizes an oath and the second imports the special name requirement through the proposed analogy. Treat the baraita’s juxtaposition of the two words as independent lexical evidence. -/
namespace Talmud.AlaAsAnOathWithoutFormalAnalogy
open Catalog

def paragraph25 : List String := ["ורבנן", "אי", "גמירי", "גזירה", "שוה", "ניבעי", "שם", "המיוחד", "אי", "לא", "גמירי", "גזירה", "שוה", "אלה", "דשבועה", "היא", "מנא", "להו"]
def paragraph26 : List String := ["נפקא", "להו", "מדתניא", "אלה", "אין", "אלה", "אלא", "לשון", "שבועה", "וכן", "הוא", "אומר", "(במדבר", "ה,", "כא)", "והשביע", "הכהן", "את", "האשה", "בשבועת", "האלה"]

def words : List String := paragraph25 ++ paragraph26
abbrev derived (analogy usage : Bool) := (analogy || usage, analogy)

theorem textualCase (a : Bool) :
    ((words.drop 1).take 7 = ["אי", "גמירי", "גזירה", "שוה", "ניבעי", "שם", "המיוחד"] ∧
     (words.drop 8).take 10 = ["אי", "לא", "גמירי", "גזירה", "שוה", "אלה", "דשבועה", "היא", "מנא", "להו"]) ∧
    ((derived a false).1 = (derived a false).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a u : Bool) :
    ((words.drop 21).take 6 = ["אלה", "אין", "אלה", "אלא", "לשון", "שבועה"] ∧
     (words.drop 33).take 6 = ["והשביע", "הכהן", "את", "האשה", "בשבועת", "האלה"]) ∧
    (derived a u = (true,false) ↔ a = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> decide

end Talmud.AlaAsAnOathWithoutFormalAnalogy
