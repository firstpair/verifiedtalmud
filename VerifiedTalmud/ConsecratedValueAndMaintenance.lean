import VerifiedTalmud.Catalog
/-! 38b:16. Model the baraita cited as an objection using a budget with no outside funds. Compute only a possible surplus. The cited distinction does not specify who receives a surplus. -/
namespace Talmud.ConsecratedValueAndMaintenance
open Catalog

def words : List String := ["תא", "שמע", "המקדיש", "עבדו", "עושה", "ואוכל", "שלא", "הקדיש", "אלא", "דמיו"]

abbrev balance57 (earnings upkeep : Nat) := earnings - upkeep
abbrev supported57 (earnings upkeep : Nat) := upkeep ≤ earnings

theorem textualCase (e u : Nat) :
    ((words.drop 2).take 4 = ["המקדיש", "עבדו", "עושה", "ואוכל"]) ∧
    (supported57 e u ↔ balance57 e u + u = e) := by
  refine ⟨by decide, ?_⟩
  unfold supported57 balance57
  omega

theorem consequence (e u : Nat) :
    ((words.drop 6).take 4 = ["שלא", "הקדיש", "אלא", "דמיו"]) ∧
    (0 < balance57 e u ↔ u < e) := by
  refine ⟨by decide, ?_⟩
  unfold balance57
  omega

end Talmud.ConsecratedValueAndMaintenance
