import VerifiedTalmud.Catalog
/-! 4a:1. The flags mark heavy rain, drizzle (urpila) and a seed lying under a clod. Drizzle benefits even a seed under a clod; that heavy rain does not reach it is the reading of “even” assumed here. The first flag marks that the seed has sprouted, the second that it is still covered. Rava likens the young Torah scholar to the covered seed: once it sprouts it keeps sprouting. That an unsprouted covered seed does not grow is the modeling assumption. -/
namespace Talmud.SproutUnderTheClod
open Catalog

def words : List String := ["עורפילא", "אפילו", "לפרצידא", "דתותי", "קלא", "מהניא", "ליה", "מאי", "עורפילא", "עורו", "פילי", "ואמר", "רבא", "האי", "צורבא", "מרבנן", "דמי", "לפרצידא", "דתותי", "קלא", "דכיון", "דנבט", "נבט"]

abbrev reaches (heavyRain drizzle underClod : Bool) := drizzle || (heavyRain && !underClod)
abbrev keepsGrowing (sprouted covered : Bool) := sprouted || !covered

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 3 = ["ואמר", "רבא", "האי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["עורפילא", "אפילו", "לפרצידא", "דתותי", "קלא", "מהניא", "ליה"]) ∧
    (reaches r true true = true ∧ reaches true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 3 = ["דכיון", "דנבט", "נבט"]) ∧
    (keepsGrowing true c = true ∧ keepsGrowing false true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SproutUnderTheClod
