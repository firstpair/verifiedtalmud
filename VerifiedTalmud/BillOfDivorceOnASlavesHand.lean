import VerifiedTalmud.Catalog
/-! 20b:10–12. The first flag records that the husband transferred the slave to his wife; the second, that writing on skin can be forged. Writing that can be forged does not make a bill of divorce, whatever the ownership of the slave. -/
namespace Talmud.BillOfDivorceOnASlavesHand
open Catalog

def paragraph10 : List String := ["בעי", "רמי", "בר", "חמא", "היו", "מוחזקים", "בעבד", "שהוא", "שלו", "וגט", "כתוב", "על", "ידו", "והרי", "הוא", "יוצא", "מתחת", "ידה", "מהו"]
def paragraph11 : List String := ["מי", "אמרינן", "אקנויי", "אקני", "לה", "או", "דלמא", "הוא", "מנפשיה", "עייל"]
def paragraph12 : List String := ["אמר", "רבא", "ותיפוק", "ליה", "דכתב", "שיכול", "להזדייף", "הוא", "ולרבא", "קשיא", "מתניתין", "על", "היד", "של", "עבד"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev divorced (slaveTransferred forgeable : Bool) : Bool := slaveTransferred && !forgeable

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 3).take 1 = ["חמא"]) else
  if p = «rava» then decide ((words.drop 30).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["היו", "מוחזקים", "בעבד", "שהוא", "שלו", "וגט", "כתוב", "על", "ידו"]) ∧
    (divorced t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 4 = ["דכתב", "שיכול", "להזדייף", "הוא"]) ∧
    (divorced t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BillOfDivorceOnASlavesHand
