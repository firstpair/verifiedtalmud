import VerifiedTalmud.Catalog
/-! 68b:15. Tithe and first fruits. Asked. -/
namespace Talmud.SecondTitheAndFirstFruits
open Catalog

def words : List String := ["אמר", "מר", "לפי", "שמצינו", "במעשר", "שני", "ובכורים", "היכן", "מצינו"]

abbrev found5069 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["לפי", "שמצינו", "במעשר", "שני", "ובכורים"]) ∧
    (found5069 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["היכן", "מצינו"]) ∧
    (found5069 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondTitheAndFirstFruits
