import VerifiedTalmud.Catalog
/-! 68a:13. Knocked down. She came out. -/
namespace Talmud.BenayahuAndAshmedai
open Catalog

def words : List String := ["כי", "נקיט", "ליה", "ואתי", "מטא", "דיקלא", "חף", "ביה", "שדייה", "מטא", "לביתא", "שדייה", "מטא", "גבי", "כובא", "דההיא", "ארמלתא", "נפקא"]

abbrev widowHut4512 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 5 = ["מטא", "דיקלא", "חף", "ביה", "שדייה"]) ∧
    (widowHut4512 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["מטא", "גבי", "כובא", "דההיא", "ארמלתא", "נפקא"]) ∧
    (widowHut4512 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenayahuAndAshmedai
