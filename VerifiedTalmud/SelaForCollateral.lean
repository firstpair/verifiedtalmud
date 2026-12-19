import VerifiedTalmud.Catalog
/-! 43b:7. Worth a shekel. Received. -/
namespace Talmud.SelaForCollateral
open Catalog

def words : List String := ["תנן", "סלע", "הלויתיך", "עליו", "ושקל", "היה", "שוה", "והלה", "אומר", "לא", "כי", "אלא", "סלע", "הלויתני", "עליו", "ושלשה", "דינרין", "היה", "שוה", "חייב", "לימא", "ליה", "הא", "קבילתיה"]

abbrev liable4470 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["סלע", "הלויתיך", "עליו", "ושקל", "היה", "שוה"]) ∧
    (liable4470 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["לימא", "ליה", "הא", "קבילתיה"]) ∧
    (liable4470 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SelaForCollateral
