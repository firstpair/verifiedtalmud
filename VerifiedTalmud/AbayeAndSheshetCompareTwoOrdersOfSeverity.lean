import VerifiedTalmud.Catalog
/-! 51a:2–3. Order by capacity to reproduce the same degree and by exemption from preparation. The two descriptions have opposite advantages, so neither dominates on both coordinates. A case at least as strong as both would have to reproduce its own degree and dispense with preparation. This isolates the additional feature in Sheshet’s answer. -/
namespace Talmud.AbayeAndSheshetCompareTwoOrdersOfSeverity
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "אביי", "כל", "דכן", "הוא", "ומה", "טומאה", "חמורה", "דקילא", "דאינה", "עושה", "כיוצא", "בה", "מטמאה", "שלא", "במחשבה", "טומאה", "קלה", "דחמירא", "דעושה", "כיוצא", "בה", "אינו", "דין", "שמטמאה", "שלא", "במחשבה"]
def paragraph3 : List String := ["אלא", "אמר", "רב", "ששת", "הכי", "קאמר", "לא", "אם", "אמרת", "בטומאה", "חמורה", "שכן", "אינה", "צריכה", "הכשר", "תאמר", "בטומאה", "קלה", "שצריכה", "הכשר"]

def words : List String := paragraph2 ++ paragraph3
def stronger (sameKind noPreparation otherSame otherFree : Bool) := (!otherSame || sameKind) && (!otherFree || noPreparation)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-sheshet» then decide ((words.drop 30).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 10).take 4 = ["דאינה", "עושה", "כיוצא", "בה"] ∧
     (words.drop 20).take 3 = ["דעושה", "כיוצא", "בה"] ∧
     (words.drop 39).take 4 = ["שכן", "אינה", "צריכה", "הכשר"] ∧
     (words.drop 46).take 2 = ["שצריכה", "הכשר"]) ∧
    (stronger true false false true = false ∧ stronger false true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 3 = ["כל", "דכן", "הוא"] ∧
     (words.drop 28).take 4 = ["אלא", "אמר", "רב", "ששת"] ∧
     (words.drop 34).take 5 = ["לא", "אם", "אמרת", "בטומאה", "חמורה"]) ∧
    ((stronger a b true false = true ∧ stronger a b false true = true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AbayeAndSheshetCompareTwoOrdersOfSeverity
