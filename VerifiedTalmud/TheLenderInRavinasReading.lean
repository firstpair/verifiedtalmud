import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60b:2–3. Restrict the classification to the three proposed descriptions and test membership in the reconstructed list. Contrast the objection with the answer without deciding other cases of attribution. -/
namespace Talmud.TheLenderInRavinasReading
open Catalog

def paragraph2 : List String := ["מכל", "מקום", "קשיא", "אמר", "רבינא", "לא", "קשיא", "הכי", "קאמר", "השאילה", "חלוקה", "לנכרית", "בעלת", "כתם", "הרי", "זו", "תולה", "בה"]
def paragraph3 : List String := ["והא", "או", "ליושבת", "על", "הכתם", "קתני", "הכי", "קאמר", "או", "ליושבת", "על", "דם", "טוהר", "בעלת", "כתם", "תולה", "בה"]

def words : List String := paragraph2 ++ paragraph3
inductive Borrower where | gentile | purityDays | priorStain deriving DecidableEq
abbrev namedCase (b : Borrower) := b == .gentile || b == .purityDays
abbrev stainRole (reparsed : Bool) := if reparsed then "lender" else "borrower"


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph2.drop 4).take 1 = ["רבינא"]) else
  false

theorem textualCase (b : Borrower) :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 9).take 5 = ["השאילה", "חלוקה", "לנכרית", "בעלת", "כתם"] ∧
     (words.drop 26).take 9 = ["או", "ליושבת", "על", "דם", "טוהר", "בעלת", "כתם", "תולה", "בה"]) ∧
    (namedCase b = true ↔ b ≠ .priorStain)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 19).take 5 = ["או", "ליושבת", "על", "הכתם", "קתני"] ∧
     (words.drop 26).take 9 = ["או", "ליושבת", "על", "דם", "טוהר", "בעלת", "כתם", "תולה", "בה"]) ∧
    (stainRole false = "borrower" ∧ stainRole true = "lender")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLenderInRavinasReading
