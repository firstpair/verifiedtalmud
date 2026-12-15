import VerifiedTalmud.Catalog
/-! 3a:4. Track the earlier difficulty for Rav Nahman and the rejection of the preparation principle for Rabba separately. Hold the earlier objection fixed. Removing a listed obstacle does not prove an account correct. -/
namespace Talmud.TwoObjectionsToEggAccounts
open Catalog

def words : List String := ["כולהו", "כרב", "נחמן", "לא", "אמרי", "כי", "קושיין", "כרבה", "נמי", "לא", "אמרי", "הכנה", "לית", "להו"]

abbrev blocked (teacher : Person) (objection denyPreparation : Bool) := (decide (teacher = «rav-nachman-b-yaakov») && objection) || (decide (teacher = «rabbah-b-nachmani») && denyPreparation)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["כרב", "נחמן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 7).take 1 = ["כרבה"]) else
  false

theorem textualCase (o d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["כולהו", "כרב", "נחמן", "לא", "אמרי", "כי", "קושיין"] ∧
     (words.drop 7).take 7 = ["כרבה", "נמי", "לא", "אמרי", "הכנה", "לית", "להו"]) ∧
    (blocked «rav-nachman-b-yaakov» o d = o ∧ blocked «rabbah-b-nachmani» o d = d) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 7 = ["כרבה", "נמי", "לא", "אמרי", "הכנה", "לית", "להו"]) ∧
    (blocked «rav-nachman-b-yaakov» true d = true ∧ (blocked «rabbah-b-nachmani» true d = false ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoObjectionsToEggAccounts
