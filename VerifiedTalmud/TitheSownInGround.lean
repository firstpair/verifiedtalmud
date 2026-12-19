import VerifiedTalmud.Catalog
/-! 58b:5. Grew. Tithe and seventh. -/
namespace Talmud.TitheSownInGround
open Catalog

def words : List String := ["הרי", "מעשר", "דאיסורו", "ע\"י", "קרקע", "ואין", "בטילתו", "על", "ידי", "קרקע", "דתניא", "ליטרא", "מעשר", "טבל", "שזרעה", "בקרקע", "והשביחה", "והרי", "היא", "כעשר", "ליטרין", "חייבת", "במעשר", "ובשביעית", "ואותה", "ליטרא", "מעשר", "עליה", "ממקום", "אחר", "לפי", "חשבון"]

abbrev liable5427 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 6 = ["ליטרא", "מעשר", "טבל", "שזרעה", "בקרקע", "והשביחה"]) ∧
    (liable5427 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["חייבת", "במעשר", "ובשביעית"]) ∧
    (liable5427 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TitheSownInGround
