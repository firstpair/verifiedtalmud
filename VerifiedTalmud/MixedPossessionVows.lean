import VerifiedTalmud.Catalog
/-! 42b:5. My property versus these properties. Consider the effect of a change of ownership alone. -/
namespace Talmud.MixedPossessionVows
open Catalog

def words : List String := ["אלא", "כי", "אמרי", "ר'", "יוחנן", "וריש", "לקיש", "בנכסי", "ורב", "ושמואל", "בנכסים", "אלו", "ולא", "פליגי:"]

def named (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["וריש", "לקיש"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["ורב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["ושמואל"]) else
  false
def continues (specified stillOwned : Bool) := specified || stillOwned

theorem transfer (s : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    named «rabbi-shimon-b-lakish» = true ∧
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 7).take 1 = ["בנכסי"] ∧
    (words.drop 10).take 2 = ["בנכסים", "אלו"] ∧
    (continues s true ≠ continues s false ↔ s = false) := by
  cases s <;> decide

theorem agree (o : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    named «rabbi-shimon-b-lakish» = true ∧
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 10).take 4 = ["בנכסים", "אלו", "ולא", "פליגי:"] ∧
    (continues true o = continues false o ↔ o = true) := by
  cases o <;> decide

end Talmud.MixedPossessionVows
