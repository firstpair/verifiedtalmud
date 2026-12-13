import VerifiedTalmud.Catalog
/-! 29a:22. Of the three cases in Rav Assi’s report, returning is required exactly when neither of the named alternatives is available. This criterion is restricted to the three examples. The request for rain and havdalah have the same return verdict but different alternatives. No function of the verdict alone determines whether the alternative is in the prayer itself. -/
namespace Talmud.AshiAndThreeOmissionsInPrayer
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אשי", "ונימרה", "בשומע", "תפלה", "דא\"ר", "תנחום", "אמר", "רב", "אסי", "טעה", "ולא", "הזכיר", "גבורות", "גשמים", "בתחיית", "המתים", "מחזירין", "אותו", "שאלה", "בברכת", "השנים", "אין", "מחזירין", "אותו", "מפני", "שיכול", "לאומרה", "בשומע", "תפלה", "והבדלה", "בחונן", "הדעת", "אין", "מחזירין", "אותו", "מפני", "שיכול", "לאומרה", "על", "הכוס", "טעה", "שאני:"]

inductive Omission where
 | praise | petition | separation
 deriving DecidableEq
def laterPrayer (x : Omission) := x == .petition
def cup (x : Omission) := x == .separation
def returns (x : Omission) := x == .praise

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «rav-assi» then decide ((words.drop 10).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase (x : Omission) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 15).take 6 = ["גבורות", "גשמים", "בתחיית", "המתים", "מחזירין", "אותו"] ∧
     (words.drop 27).take 5 = ["מפני", "שיכול", "לאומרה", "בשומע", "תפלה"] ∧
     (words.drop 38).take 5 = ["מפני", "שיכול", "לאומרה", "על", "הכוס"]) ∧
    (returns x = true ↔ laterPrayer x = false ∧ cup x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 21).take 3 = ["שאלה", "בברכת", "השנים"] ∧
     (words.drop 32).take 6 = ["והבדלה", "בחונן", "הדעת", "אין", "מחזירין", "אותו"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ x, f (returns x) = laterPrayer x) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h .petition).symm.trans (h .separation); contradiction

end Talmud.AshiAndThreeOmissionsInPrayer
