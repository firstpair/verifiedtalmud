import VerifiedTalmud.Catalog
/-! 139a:10. Read the abbreviated second reference to Reish Lakish in the light of his full name immediately before it. Record the four attributions in order. Each challenge pairs a sage’s statement here with his own earlier statement. -/
namespace Talmud.TwoInternalContradictions
open Catalog

def words : List String := ["ורמי", "דר'", "יוחנן", "אדר'", "יוחנן", "ורמי", "דר'", "שמעון", "בן", "לקיש", "אדר\"ש", "בן", "לקיש"]

abbrev comparisons := [(«rabbi-yochanan-b-napacha»,«rabbi-yochanan-b-napacha»),(«rabbi-shimon-b-lakish»,«rabbi-shimon-b-lakish»)]
abbrev begins := words.count "ורמי"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["דר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 4 = ["דר'", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["ורמי", "דר'", "יוחנן", "אדר'", "יוחנן"] ∧
     (words.drop 5).take 8 = ["ורמי", "דר'", "שמעון", "בן", "לקיש", "אדר\"ש", "בן", "לקיש"]) ∧
    (begins = comparisons.length ∧ begins = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 2 = ["אדר'", "יוחנן"] ∧
     (words.drop 10).take 3 = ["אדר\"ש", "בן", "לקיש"]) ∧
    (∀ p ∈ comparisons, p.1 = p.2) := by
  refine ⟨by decide, ?_⟩
  intro p h; simp [comparisons] at h; rcases h with h | h <;> subst p <;> rfl

end Talmud.TwoInternalContradictions
