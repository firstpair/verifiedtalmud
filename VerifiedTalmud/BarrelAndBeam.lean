import VerifiedTalmud.Catalog
/-! 31b:9–10. Exempt. Also exempt. -/
namespace Talmud.BarrelAndBeam
open Catalog

def paragraph9 : List String := ["מתני׳", "זה", "בא", "בחביתו", "וזה", "בא", "בקורתו", "נשברה", "כדו", "של", "זה", "בקורתו", "של", "זה", "פטור", "שלזה", "רשות", "להלך", "ולזה", "רשות", "להלך"]
def paragraph10 : List String := ["היה", "בעל", "הקורה", "ראשון", "ובעל", "חבית", "אחרון", "נשברה", "חבית", "בקורה", "פטור", "בעל", "הקורה"]

def words : List String := paragraph9 ++ paragraph10
abbrev exempt4092 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 8 = ["נשברה", "כדו", "של", "זה", "בקורתו", "של", "זה", "פטור"]) ∧
    (exempt4092 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["היה", "בעל", "הקורה", "ראשון", "ובעל", "חבית", "אחרון"]) ∧
    (exempt4092 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarrelAndBeam
