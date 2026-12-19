import VerifiedTalmud.Catalog
/-! 47b:3. Asked. Void. -/
namespace Talmud.FromSicariconThenOwner
open Catalog

def words : List String := ["מאי", "קמ\"ל", "תנינא", "לקח", "מסיקריקון", "וחזר", "ולקח", "מבעל", "הבית", "מקחו", "בטל"]

abbrev void4161 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מאי", "קמ\"ל"]) ∧
    (void4161 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 8 = ["לקח", "מסיקריקון", "וחזר", "ולקח", "מבעל", "הבית", "מקחו", "בטל"]) ∧
    (void4161 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromSicariconThenOwner
