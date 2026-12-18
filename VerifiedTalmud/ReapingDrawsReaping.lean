import VerifiedTalmud.Catalog
/-! 71a:1. The flag says whether the labor is the same. It remains. -/
namespace Talmud.ReapingDrawsReaping
open Catalog

def words : List String := ["קצירה", "גוררת", "קצירה", "וטחינה", "גוררת", "טחינה", "אבל", "נודע", "לו", "על", "קצירה", "של", "זדון", "שבת", "ושגגת", "מלאכות", "קצירה", "גוררת", "קצירה", "וטחינה", "שעמה", "וטחינה", "שכנגדה", "במקומה", "עומדת"]

abbrev atoned3369 (sameLabor : Bool) : Bool := sameLabor

theorem textualCase  :
    ((words.drop 0).take 6 = ["קצירה", "גוררת", "קצירה", "וטחינה", "גוררת", "טחינה"]) ∧
    (atoned3369 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["וטחינה", "שכנגדה", "במקומה", "עומדת"]) ∧
    (atoned3369 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReapingDrawsReaping
