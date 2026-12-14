import VerifiedTalmud.Catalog
/-! 94a:15. Mar Zutra says Afrikei, Rabbi Ḥanina the Selug Mountains: two places proposed. At each stage they praised the new land as equal to their own; at the second Shush they called it twice as good. -/
namespace Talmud.WhereTheTenTribesWereExiled
open Catalog

def words : List String := ["להיכא", "אגלי", "להו", "מר", "זוטרא", "אמר", "לאפריקי", "ורבי", "חנינא", "אמר", "להרי", "סלוג", "אבל", "ישראל", "ספרו", "בגנותה", "של", "ארץ", "ישראל", "כי", "מטו", "שוש", "אמרי", "שויא", "כי", "ארעין", "כי", "מטו", "עלמין", "אמרו", "כעלמין", "כי", "מטו", "שוש", "תרי", "אמרי", "על", "חד", "תרין"]

abbrev placesProposed (zutrasView chaninasView : Bool) : Nat := (if zutrasView then 1 else 0) + (if chaninasView then 1 else 0)
abbrev praised (stage ours : Nat) : Nat := if 3 ≤ stage then 2 * ours else ours

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 3).take 3 = ["מר", "זוטרא", "אמר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 7).take 3 = ["ורבי", "חנינא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 9 = ["מר", "זוטרא", "אמר", "לאפריקי", "ורבי", "חנינא", "אמר", "להרי", "סלוג"]) ∧
    (placesProposed true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 31).take 8 = ["כי", "מטו", "שוש", "תרי", "אמרי", "על", "חד", "תרין"]) ∧
    (praised 3 n = 2 * n ∧ praised 1 n = n) := by
  refine ⟨by decide, ?_⟩
  simp [praised]

end Talmud.WhereTheTenTribesWereExiled
