import VerifiedTalmud.Catalog
/-! 8b:6. Represent the self-carried document as sufficient for freedom with the property grant still unproved. Apply the same binary decision to both clauses and compare it with their separate dispositions. -/
namespace Talmud.FreedomAndPropertyInOneDocument
open Catalog

def words : List String := ["ת\"ר", "עבד", "שהביא", "גיטו", "וכתוב", "בו", "עצמך", "ונכסיי", "קנויין", "לך", "עצמו", "קנה", "נכסים", "לא", "קנה:"]

abbrev acquired (personalProof assetProof : Bool) := (personalProof, assetProof)

theorem textualCase  :
    ((words.drop 1).take 9 = ["עבד", "שהביא", "גיטו", "וכתוב", "בו", "עצמך", "ונכסיי", "קנויין", "לך"] ∧
     (words.drop 10).take 5 = ["עצמו", "קנה", "נכסים", "לא", "קנה:"]) ∧
    (acquired true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    ((words.drop 10).take 5 = ["עצמו", "קנה", "נכסים", "לא", "קנה:"]) ∧
    (acquired u u ≠ acquired true false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.FreedomAndPropertyInOneDocument
