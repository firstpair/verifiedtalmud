import VerifiedTalmud.Catalog
/-! 28a:7. Priests and Levites. Pestle thieves and fig cutters. -/
namespace Talmud.FamiliesOfWoodOffering
open Catalog

def words : List String := ["ועמהם", "כהנים", "ולוים", "וכל", "מי", "כו':", "תנו", "רבנן", "מה", "היו", "בני", "גונבי", "עלי", "ובני", "קוצעי", "קציעות"]

abbrev families4751 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ועמהם", "כהנים", "ולוים"]) ∧
    (families4751 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 8 = ["מה", "היו", "בני", "גונבי", "עלי", "ובני", "קוצעי", "קציעות"]) ∧
    (families4751 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FamiliesOfWoodOffering
