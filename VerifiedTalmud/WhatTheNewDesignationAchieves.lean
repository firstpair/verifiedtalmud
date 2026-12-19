import VerifiedTalmud.Catalog
/-! 67a:5–8. Compare the challenge based on a new vessel name with the reply allowing leniency in this rabbinic case only if the pipe was never a detached vessel. Take the objection with despair assumed. A model also requiring a new designation accommodates the change from untithed to separated produce and ordinary to sacred property. It supplies a counterexample to the inference from these acts alone. -/
namespace Talmud.WhatTheNewDesignationAchieves
open Catalog

def paragraph5 : List String := ["ואי", "אמרת", "שינוי", "השם", "מילתא", "היא", "אפי'", "קבעו", "ולבסוף", "חקקו", "נמי", "ליפסל"]
def paragraph6 : List String := ["שאני", "שאיבה", "דמדרבנן", "היא", "אי", "הכי", "אפילו", "דרישא", "נמי", "התם", "איכא", "תורת", "כלי", "עליו", "בתלוש", "הכא", "אין", "תורת", "כלי", "עליו", "בתלוש"]
def paragraph7 : List String := ["מיתיבי", "הגנב", "והגזלן", "והאנס", "הקדישן", "הקדש", "ותרומתן", "תרומה", "ומעשרותן", "מעשר"]
def paragraph8 : List String := ["אמרי", "התם", "איכא", "שינוי", "השם", "דמעיקרא", "טיבלא", "והשתא", "תרומה", "הקדש", "מעיקרא", "חולין", "והשתא", "הקדש"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def drawn (madeLoose rabbinic : Bool) := madeLoose || !rabbinic
def acquisition (despair renamed : Bool) := despair && renamed

theorem textualCase (rabbinic : Bool) :
    ((words.drop 2).take 10 = ["שינוי", "השם", "מילתא", "היא", "אפי'", "קבעו", "ולבסוף", "חקקו", "נמי", "ליפסל"] ∧
     (words.drop 12).take 4 = ["שאני", "שאיבה", "דמדרבנן", "היא"] ∧
     (words.drop 27).take 6 = ["הכא", "אין", "תורת", "כלי", "עליו", "בתלוש"]) ∧
    (drawn true rabbinic ≠ drawn false rabbinic ↔ rabbinic = true) := by
  refine ⟨by decide, ?_⟩
  cases rabbinic <;> decide

theorem consequence (d : Bool) :
    ((words.drop 34).take 9 = ["הגנב", "והגזלן", "והאנס", "הקדישן", "הקדש", "ותרומתן", "תרומה", "ומעשרותן", "מעשר"] ∧
     (words.drop 48).take 9 = ["דמעיקרא", "טיבלא", "והשתא", "תרומה", "הקדש", "מעיקרא", "חולין", "והשתא", "הקדש"]) ∧
    (acquisition true true = true ∧ acquisition true false = false ∧ (acquisition d true ≠ acquisition d false ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhatTheNewDesignationAchieves
