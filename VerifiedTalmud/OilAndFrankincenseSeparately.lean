import VerifiedTalmud.Catalog
/-! 59b:5. Liable alone. Liable alone. -/
namespace Talmud.OilAndFrankincenseSeparately
open Catalog

def words : List String := ["מתני׳", "וחייב", "על", "השמן", "בפני", "עצמו", "וחייב", "על", "לבונה", "בפני", "עצמה", "נתן", "עליה", "שמן", "פסלה", "לבונה", "ילקטנה"]

abbrev liable3863 : Nat := 2

theorem textualCase  :
    ((words.drop 1).take 5 = ["וחייב", "על", "השמן", "בפני", "עצמו"]) ∧
    (liable3863 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["וחייב", "על", "לבונה", "בפני", "עצמה"]) ∧
    (liable3863 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilAndFrankincenseSeparately
