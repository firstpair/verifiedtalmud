import VerifiedTalmud.Catalog
/-! 44a:3. Precise. Yes. -/
namespace Talmud.EnterWithoutPartition
open Catalog

def words : List String := ["דיקא", "נמי", "דקאמר", "ליה", "יכנס", "מאי", "יכנס", "לאו", "בלא", "מחיצה"]

abbrev partition4506 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["דיקא", "נמי", "דקאמר", "ליה", "יכנס"]) ∧
    (partition4506 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["לאו", "בלא", "מחיצה"]) ∧
    (partition4506 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnterWithoutPartition
