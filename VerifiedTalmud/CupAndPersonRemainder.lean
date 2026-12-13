import VerifiedTalmud.Catalog
/-! 34b:4. The two conditional clauses in Rav Zevid’s version do not presuppose an answer to the first question. -/
namespace Talmud.CupAndPersonRemainder
open Catalog

def words : List String := ["רב", "זביד", "מתני", "הכי", "בעא", "מיניה", "ריש", "לקיש", "מרבי", "יוחנן", "כוס", "פסול", "מהו", "שיעשה", "שירים", "אמר", "ליה", "פסול", "גופיה", "מאי", "סבירא", "לך", "אי", "פסול", "משוי", "שירים", "כוס", "פסול", "נמי", "משוי", "שירים", "אי", "פסול", "לא", "משוי", "שירים", "כוס", "פסול", "נמי", "לא", "משוי", "שירים"]

def named (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 2 = ["רב", "זביד"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["מרבי", "יוחנן"]) else
  false
def answer (person cup : Bool) := (!person || cup) && (person || !cup)

theorem equivalence (p c : Bool) :
    named «rav-zevid» = true ∧
    named «rabbi-shimon-b-lakish» = true ∧
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 22).take 9 = ["אי", "פסול", "משוי", "שירים", "כוס", "פסול", "נמי", "משוי", "שירים"] ∧
    (words.drop 31).take 11 = ["אי", "פסול", "לא", "משוי", "שירים", "כוס", "פסול", "נמי", "לא", "משוי", "שירים"] ∧
    (answer p c = true ↔ p = c) := by
  cases p <;> cases c <;> decide

theorem underdetermined :
    named «rav-zevid» = true ∧
    named «rabbi-shimon-b-lakish» = true ∧
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 17).take 5 = ["פסול", "גופיה", "מאי", "סבירא", "לך"] ∧
    (answer true true = true ∧ answer false false = true) := by
  decide

end Talmud.CupAndPersonRemainder
