import VerifiedTalmud.Catalog
/-! 47a:8. The pair records acquisition and a claim for overreaching. Acquisition holds in both cases and the claim tracks unfairness. The Gemara only proposes that Rav Huna treats coins as a medium of exchange. This model does not adopt the proposal. -/
namespace Talmud.CoinsAsExchangeSuggestion
open Catalog

def words : List String := ["אמר", "מר", "מכור", "לי", "באלו", "קנה", "ויש", "לו", "עליו", "אונאה", "לימא", "סבר", "רב", "הונא", "מטבע", "נעשה", "חליפין"]

abbrev sale (unfair : Bool) : Bool × Bool := (true, unfair)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 12).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 2).take 8 = ["מכור", "לי", "באלו", "קנה", "ויש", "לו", "עליו", "אונאה"]) ∧
    ((sale u).1 = true ∧ ((sale u).2 = true ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 10).take 7 = ["לימא", "סבר", "רב", "הונא", "מטבע", "נעשה", "חליפין"]) ∧
    (sale a = sale b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CoinsAsExchangeSuggestion
