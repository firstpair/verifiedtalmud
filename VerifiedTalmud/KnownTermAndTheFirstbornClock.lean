import VerifiedTalmud.Catalog
/-! 7a:1–2. For the blemished firstborn the objection invokes the ordinary wait until day eight where gestational maturity is uncertain. Number birth as day one. Certainty of complete gestation resolves the viability concern. The start moves seven days earlier in this comparison. -/
namespace Talmud.KnownTermAndTheFirstbornClock
open Catalog

def paragraph1 : List String := ["הא", "בבעל", "מום"]
def paragraph2 : List String := ["בעל", "מום", "מי", "מצי", "אכיל", "ליה", "דקים", "ליה", "ביה", "שכלו", "לו", "חדשיו"]

def words : List String := paragraph1 ++ paragraph2
abbrev first138 (fullTermKnown : Bool) := if fullTermKnown then 1 else 8

theorem textualCase  :
    ((words.drop 0).take 3 = ["הא", "בבעל", "מום"] ∧
     (words.drop 3).take 6 = ["בעל", "מום", "מי", "מצי", "אכיל", "ליה"]) ∧
    (first138 false = 8 ∧ 1 < first138 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    ((words.drop 9).take 6 = ["דקים", "ליה", "ביה", "שכלו", "לו", "חדשיו"]) ∧
    ((first138 k = 1 ↔ k = true) ∧ first138 false - first138 true = 7) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KnownTermAndTheFirstbornClock
