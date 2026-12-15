import VerifiedTalmud.Catalog
/-! 31b:1–4. Use the intentional vessel case with enough water. Compare the proposed decree and its rejection. Keep the independent requirement of ground contact for immersion. -/
namespace Talmud.GroundedWaveAndAirborneArc
open Catalog

def paragraph1 : List String := ["וכלים", "דומיא", "דאדם", "מה", "אדם", "דבעינן", "כוונה", "אף", "כלים", "נמי", "דקא", "מכוין", "להו", "אדם"]
def paragraph2 : List String := ["וכי", "תימא", "ביושב", "ומצפה", "מאי", "למימרא"]
def paragraph3 : List String := ["מהו", "דתימא", "ליגזר", "משום", "חרדלית", "של", "גשמים", "אי", "נמי", "ליגזר", "ראשין", "אטו", "כיפין", "קמ\"ל", "דלא", "גזרינן"]
def paragraph4 : List String := ["ומנא", "תימרא", "דלא", "מטבלינן", "בכיפין", "דתנן", "מטבילין", "בראשין", "ואין", "מטבילין", "בכיפין", "שאין", "מטבילין", "באויר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev immersion (intended grounded decree : Bool) := intended && grounded && !decree

theorem textualCase (i : Bool) :
    ((words.drop 7).take 7 = ["אף", "כלים", "נמי", "דקא", "מכוין", "להו", "אדם"] ∧
     (words.drop 29).take 7 = ["ליגזר", "ראשין", "אטו", "כיפין", "קמ\"ל", "דלא", "גזרינן"]) ∧
    (immersion i true true ≠ immersion i true false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 42).take 8 = ["מטבילין", "בראשין", "ואין", "מטבילין", "בכיפין", "שאין", "מטבילין", "באויר"]) ∧
    (immersion i false false = false ∧ immersion i true false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GroundedWaveAndAirborneArc
