import VerifiedTalmud.Catalog
/-! 54b:1. The first flag records that the agent consulted his employer, the second that the case requires consulting him. Naḥmani is Abaye, whose ruling Rava approves: an agent who acted on his own where he had to consult did not perform his mission. -/
namespace Talmud.AgentWhoDidNotConsult
open Catalog

def words : List String := ["מי", "לא", "מודה", "רבי", "עקיבא", "דצריך", "אימלוכי", "איתמר", "שמעתא", "קמיה", "דרבא", "אמר", "להון", "שפיר", "אמר", "נחמני"]

abbrev missionDone (consulted mustConsult : Bool) := consulted || !mustConsult

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 3 = ["מודה", "רבי", "עקיבא"]) else
  if p = «rava» then decide ((words.drop 9).take 2 = ["קמיה", "דרבא"]) else
  if p = «abaye» then decide ((words.drop 13).take 3 = ["שפיר", "אמר", "נחמני"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 2 = ["דצריך", "אימלוכי"]) ∧
    (missionDone c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 3 = ["שפיר", "אמר", "נחמני"]) ∧
    (missionDone false true = false ∧ missionDone false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentWhoDidNotConsult
