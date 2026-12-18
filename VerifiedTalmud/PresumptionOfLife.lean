import VerifiedTalmud.Catalog
/-! 7b:3. The flag says whether there is a presumption of life. Still permitted. -/
namespace Talmud.PresumptionOfLife
open Catalog

def words : List String := ["מהו", "דתימא", "התם", "הוא", "דהוה", "ליה", "חזקה", "דחיותא", "אבל", "הכא", "דלא", "הוה", "ליה", "חזקה", "דחיותא", "מעיקרא", "אימא", "לא", "קמ\"ל:"]

abbrev mayBringKnife3308 (presumedAlive : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["מהו", "דתימא", "התם", "הוא", "דהוה", "ליה", "חזקה", "דחיותא"]) ∧
    (mayBringKnife3308 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 11 = ["אבל", "הכא", "דלא", "הוה", "ליה", "חזקה", "דחיותא", "מעיקרא", "אימא", "לא", "קמ\"ל:"]) ∧
    (mayBringKnife3308 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresumptionOfLife
