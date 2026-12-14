import VerifiedTalmud.Catalog
/-! 77b:2. The first flag marks a reading extending the Mishnah to unblemished animals. The second marks a blemished animal. Only an unblemished animal under the narrower reading falls outside. -/
namespace Talmud.UnblemishedScopeQuestion
open Catalog

def words : List String := ["בשלמא", "רבי", "יוחנן", "לא", "אמר", "כרבי", "שמעון", "בן", "לקיש", "דקא", "בעי", "לאוקמה", "למתניתין", "אפילו", "בתמימין", "אלא", "ריש", "לקיש", "מאי", "טעמא", "לא", "אמר", "כרבי", "יוחנן"]

abbrev covered (broad blemished : Bool) := broad || blemished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 1 = ["לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 6 = ["דקא", "בעי", "לאוקמה", "למתניתין", "אפילו", "בתמימין"]) ∧
    (covered true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 9 = ["אלא", "ריש", "לקיש", "מאי", "טעמא", "לא", "אמר", "כרבי", "יוחנן"]) ∧
    (covered a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UnblemishedScopeQuestion
