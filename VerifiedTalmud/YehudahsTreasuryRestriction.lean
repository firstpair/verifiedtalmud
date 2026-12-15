import VerifiedTalmud.Catalog
/-! 42a:1. Restrict the comparison to the listed defects and an unblemished animal. Track violation by actual dedication for upkeep separately from eligibility. -/
namespace Talmud.YehudahsTreasuryRestriction
open Catalog

def words : List String := ["רבי", "יהודה", "היא", "דתניא", "(ויקרא", "כב,", "כג)", "שור", "ושה", "שרוע", "וקלוט", "נדבה", "תעשה", "אותו", "אותו", "אתה", "מתפיס", "לבדק", "הבית", "ואי", "אתה", "מתפיס", "תמימים", "לבדק", "הבית", "מכאן", "אמרו", "כל", "המתפיס", "תמימים", "לבדק", "הבית", "עובר", "בעשה"]

abbrev permitted (blemished : Bool) := blemished
abbrev breach (dedicated blemished : Bool) := dedicated && !permitted blemished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 11 = ["אותו", "אתה", "מתפיס", "לבדק", "הבית", "ואי", "אתה", "מתפיס", "תמימים", "לבדק", "הבית"]) ∧
    (permitted true = true ∧ permitted false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 7 = ["כל", "המתפיס", "תמימים", "לבדק", "הבית", "עובר", "בעשה"]) ∧
    (breach d b = true ↔ d = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

end Talmud.YehudahsTreasuryRestriction
