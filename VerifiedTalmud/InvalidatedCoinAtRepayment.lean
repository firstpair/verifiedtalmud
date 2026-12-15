import VerifiedTalmud.Catalog
/-! 97a:16. Compare keeping the specified type with requiring currency in circulation. Assume a replacement is current. Rav’s ruling introduced here continues on 97b. Consider only the original type and a distinct circulating substitute in the local market. -/
namespace Talmud.InvalidatedCoinAtRepayment
open Catalog

def words : List String := ["איתמר", "המלוה", "את", "חבירו", "על", "המטבע", "ונפסלה", "המטבע", "רב", "אמר"]

abbrev specified (original : Bool) := original
abbrev current (original invalidated : Bool) := !original || !invalidated

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 2 = ["רב", "אמר"]) else
  false

theorem textualCase (invalid : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 1).take 7 = ["המלוה", "את", "חבירו", "על", "המטבע", "ונפסלה", "המטבע"]) ∧
    (specified true = true ∧ (current true invalid = false ↔ invalid = true)) := by
  refine ⟨by decide, ?_⟩
  cases invalid <;> decide

theorem consequence (coin : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["ונפסלה", "המטבע", "רב", "אמר"]) ∧
    (¬ (specified coin = true ∧ current coin true = true)) := by
  refine ⟨by decide, ?_⟩
  cases coin <;> decide

end Talmud.InvalidatedCoinAtRepayment
