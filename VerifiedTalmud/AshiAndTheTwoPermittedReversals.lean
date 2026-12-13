import VerifiedTalmud.Catalog
/-! 59b:8–9. Index the nouns and their objects in the order given in the quotation. Both original pairings preserve the index and both reversals change it. For either noun precisely one of the two possible objects forms a cited pair. Switching only the object always reverses that classification. -/
namespace Talmud.AshiAndTheTwoPermittedReversals
open Catalog

def paragraph8 : List String := ["א\"ל", "רבא", "מפרקין", "לרב", "אשי", "מנא", "הא", "מילתא", "דאמור", "רבנן", "אין", "זנות", "לבהמה", "דכתיב", "(דברים", "כג,", "יט)", "לא", "תביא", "אתנן", "זונה", "ומחיר", "כלב"]
def paragraph9 : List String := ["ותנן", "אתנן", "כלב", "ומחיר", "זונה", "מותרין", "(משום)", "שנאמר", "(דברים", "כג,", "יט)", "גם", "שניהם", "שנים", "ולא", "ארבעה"]

def words : List String := paragraph8 ++ paragraph9
def citedPair (firstTerm firstObject : Bool) := firstTerm == firstObject

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 6 = ["לא", "תביא", "אתנן", "זונה", "ומחיר", "כלב"] ∧
     (words.drop 24).take 5 = ["אתנן", "כלב", "ומחיר", "זונה", "מותרין"]) ∧
    (citedPair a b = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 34).take 2 = ["גם", "שניהם"] ∧
     (words.drop 36).take 3 = ["שנים", "ולא", "ארבעה"]) ∧
    (citedPair a b ≠ citedPair a (!b) ∧ citedPair a b = citedPair (!a) (!b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AshiAndTheTwoPermittedReversals
