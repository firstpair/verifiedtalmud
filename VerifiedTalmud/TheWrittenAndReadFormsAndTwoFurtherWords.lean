import VerifiedTalmud.Catalog
/-! 73a:11. Encode the written form first and the pronounced form second as separate textual hooks. Sin and death distinguish excision from judicial death. These are classifications by sanction, distinct from the first two descriptions even where their applications overlap. -/
namespace Talmud.TheWrittenAndReadFormsAndTwoFurtherWords
open Catalog

def words : List String := ["מנה\"מ", "אמר", "קרא", "(דברים", "כב,", "כו)", "ולנערה", "לא", "תעשה", "דבר", "אין", "לנערה", "חטא", "מות", "נער", "זה", "זכור", "נערה", "זו", "נערה", "המאורסה", "חטא", "אלו", "חייבי", "כריתות", "מות", "אלו", "חייבי", "מיתות", "ב\"ד"]

inductive Scope where | male | betrothed | excision | judicialDeath deriving DecidableEq
abbrev reading (lastPair second : Bool) := if lastPair then (if second then Scope.judicialDeath else .excision) else (if second then .betrothed else .male)

theorem textualCase  :
    ((words.drop 14).take 7 = ["נער", "זה", "זכור", "נערה", "זו", "נערה", "המאורסה"]) ∧
    (reading false false = .male ∧ reading false true = .betrothed) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 21).take 9 = ["חטא", "אלו", "חייבי", "כריתות", "מות", "אלו", "חייבי", "מיתות", "ב\"ד"]) ∧
    (reading true false ≠ reading true true ∧ reading true a ≠ reading false b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheWrittenAndReadFormsAndTwoFurtherWords
