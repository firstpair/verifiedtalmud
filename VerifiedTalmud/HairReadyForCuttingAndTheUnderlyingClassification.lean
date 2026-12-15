import VerifiedTalmud.Catalog
/-! 39a:6–8. The first flag tracks movability of the body under the historical legal analogy and the second tracks attached hair. Both views fix the underlying classification and differ only about treating the hair as already cut. -/
namespace Talmud.HairReadyForCuttingAndTheUnderlyingClassification
open Catalog

def paragraph6 : List String := ["אלא", "דכולי", "עלמא", "קדוש", "והכא", "בהא", "קמיפלגי", "דמר", "סבר", "עבדא", "כמקרקעי", "דמי", "ומר", "סבר", "כמטלטלי", "דמי"]
def paragraph7 : List String := ["אי", "הכי", "אדמיפלגי", "בשערו", "ליפלגו", "בגופו"]
def paragraph8 : List String := ["אלא", "דכולי", "עלמא", "עבדא", "כמקרקעי", "דמי", "והכא", "בשערו", "העומד", "ליגזז", "קמיפלגי", "מ\"ס", "כגזוז", "דמי", "ומר", "סבר", "לאו", "כגזוז", "דמי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev initial57 (movable : Bool) := (movable,movable)
abbrev revised57 (asCut : Bool) := (false,asCut)

theorem textualCase (a b : Bool) :
    ((words.drop 9).take 7 = ["עבדא", "כמקרקעי", "דמי", "ומר", "סבר", "כמטלטלי", "דמי"] ∧
     (words.drop 18).take 4 = ["אדמיפלגי", "בשערו", "ליפלגו", "בגופו"]) ∧
    ((initial57 a).2 ≠ (initial57 b).2 → (initial57 a).1 ≠ (initial57 b).1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 23).take 5 = ["דכולי", "עלמא", "עבדא", "כמקרקעי", "דמי"] ∧
     (words.drop 33).take 8 = ["מ\"ס", "כגזוז", "דמי", "ומר", "סבר", "לאו", "כגזוז", "דמי"]) ∧
    ((revised57 true).1 = (revised57 false).1 ∧ (revised57 true).2 ≠ (revised57 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HairReadyForCuttingAndTheUnderlyingClassification
