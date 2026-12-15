import VerifiedTalmud.Catalog
/-! 34b:1. Represent suitability by one predicate and compare the readings only as to sanctification by contact. Assume a common assessment of suitability. The examples may still differ in how they classify a particular object. -/
namespace Talmud.LambsAndBurntOfferingAsExamples
open Catalog

def words : List String := ["(שמות", "כט,", "לז)", "כל", "הנוגע", "במזבח", "יקדש", "שומע", "אני", "בין", "ראוי", "בין", "שאינו", "ראוי", "ת\"ל", "(שמות", "כט,", "לח)", "כבשים", "מה", "כבשים", "ראויין", "אף", "כל", "ראוי", "ר'", "עקיבא", "אומר", "(שמות", "כט,", "כה)", "עולה", "מה", "עולה", "ראויה", "אף", "כל", "ראוי"]

abbrev broad (touch : Bool) := touch
abbrev lambs (touch fit : Bool) := touch && fit
abbrev burnt (touch fit : Bool) := fit && touch

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 25).take 2 = ["ר'", "עקיבא"]) else
  false

theorem textualCase (t f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 4 = ["כל", "הנוגע", "במזבח", "יקדש"] ∧
     (words.drop 18).take 7 = ["כבשים", "מה", "כבשים", "ראויין", "אף", "כל", "ראוי"]) ∧
    (broad t ≠ lambs t f ↔ t = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (t f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 2 = ["עקיבא", "אומר"] ∧
     (words.drop 31).take 7 = ["עולה", "מה", "עולה", "ראויה", "אף", "כל", "ראוי"]) ∧
    (lambs t f = burnt t f) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.LambsAndBurntOfferingAsExamples
