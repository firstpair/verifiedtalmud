import VerifiedTalmud.Catalog
/-! 42a:16–17. For the leavened grain products at issue, Rabbi Eliezer adds cosmetics to the ordinary list. Restrict the model to the warning for these mixtures. The text expressly excludes karet here. The first flag adds the extension for cosmetics. -/
namespace Talmud.LeavenCosmeticsWarning
open Catalog

def paragraph16 : List String := ["ר\"א", "אומר", "אף", "תכשיטי", "נשים"]
def paragraph17 : List String := ["זה", "הכלל", "כל", "שהוא", "ממין", "דגן", "הרי", "זה", "עובר", "בפסח", "הרי", "אלו", "באזהרה", "ואין", "בהן", "משום", "כרת:"]

def words : List String := paragraph16 ++ paragraph17
def warned (eliezer cosmetic : Bool) : Bool := !cosmetic || eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["ר\"א", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["ר\"א", "אומר", "אף", "תכשיטי", "נשים"]) ∧
    (warned true true = true ∧ warned false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (eliezer cosmetic : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 8 = ["כל", "שהוא", "ממין", "דגן", "הרי", "זה", "עובר", "בפסח"] ∧
     (words.drop 15).take 7 = ["הרי", "אלו", "באזהרה", "ואין", "בהן", "משום", "כרת:"]) ∧
    (warned eliezer cosmetic = false ↔ cosmetic = true ∧ eliezer = false) := by
  refine ⟨by decide, ?_⟩
  cases eliezer <;> cases cosmetic <;> decide

end Talmud.LeavenCosmeticsWarning
