import VerifiedTalmud.Catalog
/-! 39a:14. The first flag says the claim is for damage, the second that a steward was appointed. Debts are not collected from minor orphans, but damage is different. When a steward was appointed for the orphans’ damaging ox, payment is collected from the orphans’ best land. -/
namespace Talmud.DamagerPaysFromTheOrphansBestLand
open Catalog

def words : List String := ["אלא", "לעולם", "לא", "תיפוך", "ומזיק", "שאני", "רבי", "יוחנן", "אמר", "מעליית", "יתומים", "דאי", "אמרת", "מעליית", "אפוטרופוס"]

abbrev collectsFromOrphans (isDamage stewardAppointed : Bool) : Bool := isDamage && stewardAppointed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 2 = ["ומזיק", "שאני"]) ∧
    (collectsFromOrphans false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["רבי", "יוחנן", "אמר", "מעליית", "יתומים"]) ∧
    (collectsFromOrphans true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DamagerPaysFromTheOrphansBestLand
