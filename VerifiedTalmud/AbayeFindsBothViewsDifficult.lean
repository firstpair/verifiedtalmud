import VerifiedTalmud.Catalog
/-! 124b:17. The first flag marks a difficulty for Rabba’s own view, the second one for Rav Naḥman’s; Abaye says both are difficult. The count reaches two only when each view is difficult on its own terms. -/
namespace Talmud.AbayeFindsBothViewsDifficult
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "לרבה", "לדידך", "קשיא", "לרב", "נחמן", "קשיא", "לדידך", "קשיא"]

abbrev difficulties (forRabba forNahman : Bool) : Nat := (if forRabba then 1 else 0) + (if forNahman then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["לרבה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["לדידך", "קשיא", "לרב", "נחמן", "קשיא"]) ∧
    (difficulties true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["אמר", "ליה", "אביי", "לרבה"]) ∧
    (difficulties a b = 2 ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AbayeFindsBothViewsDifficult
