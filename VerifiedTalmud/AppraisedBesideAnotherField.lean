import VerifiedTalmud.Catalog
/-! 58b:3–5. The first flag says the verse says “another” field, the second that the phrase stands in the payment clause. Placed in the grazing clause, it teaches that the damage is appraised relative to another field. Had that been the only point, the verse would have said “his fellow’s field”; saying “another” field teaches the appraisal as well. -/
namespace Talmud.AppraisedBesideAnotherField
open Catalog

def paragraph3 : List String := ["אמר", "רב", "מתנה", "דאמר", "קרא", "(שמות", "כב,", "ד)", "ובער", "בשדה", "אחר", "מלמד", "ששמין", "על", "גב", "שדה", "אחר"]
def paragraph4 : List String := ["האי", "ובער", "בשדה", "אחר", "מבעי", "ליה", "לאפוקי", "רה\"ר"]
def paragraph5 : List String := ["א\"כ", "לכתוב", "רחמנא", "ובער", "בשדה", "חבירו", "א\"נ", "שדה", "אחר", "מאי", "בשדה", "אחר", "ששמין", "על", "גב", "שדה", "אחר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev teaches (saysAnother inPaymentClause : Bool) : Bool := saysAnother && !inPaymentClause

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 1).take 2 = ["רב", "מתנה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 8).take 9 = ["ובער", "בשדה", "אחר", "מלמד", "ששמין", "על", "גב", "שדה", "אחר"]) ∧
    (teaches true false = true ∧ teaches c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 26).take 5 = ["לכתוב", "רחמנא", "ובער", "בשדה", "חבירו"]) ∧
    (teaches false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AppraisedBesideAnotherField
