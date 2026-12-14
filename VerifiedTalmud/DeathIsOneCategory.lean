import VerifiedTalmud.Catalog
/-! 56a:11. The first flag says the two kinds of death belong to one category, the second that the proof comes from court-imposed death. Rava says Shmuel answers well, since death is one category, so a proof from court-imposed death applies to death by Heaven. Were they different categories, a proof drawn from court-imposed death would not carry over; a proof from the same kind of death would. -/
namespace Talmud.DeathIsOneCategory
open Catalog

def words : List String := ["רבא", "אמר", "שמואל", "שפיר", "קא", "משני", "ליה", "שם", "מיתה", "בעולם:"]

abbrev proofApplies (sameCategory sourceIsCourtDeath : Bool) : Bool := sameCategory || !sourceIsCourtDeath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 3 = ["אמר", "שמואל", "שפיר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 4 = ["שפיר", "קא", "משני", "ליה"]) ∧
    (proofApplies true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 2 = ["שם", "מיתה"]) ∧
    (proofApplies false true = false ∧ proofApplies s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DeathIsOneCategory
