import VerifiedTalmud.Catalog
/-! 54b:2. Rav Kahana’s numbered identity remains open. Separate a gap between stones from damage to a stone itself. Assume removing the temporary insert leaves a gap without cutting a stone, as in the proposed analogy. -/
namespace Talmud.HollowCornersAndWholeStones
open Catalog

def words : List String := ["דמחית", "מידי", "מתותיה", "ושקיל", "ליה", "דאי", "לא", "תימא", "הכי", "הא", "דאמר", "רב", "כהנא", "אבנים", "של", "קרנות", "חלולות", "היו", "דכתיב", "(זכריה", "ט,", "טו)", "ומלאו", "כמזרק", "כזויות", "מזבח", "הכא", "נמי", "אבנים", "שלמות", "אמר", "רחמנא", "אלא", "דמחית", "מידי", "מתותיה", "ושקיל", "ליה", "ה\"נ", "דמחית", "מידי", "מתותיה", "ושקיל", "ליה"]

abbrev acceptable (gap cutStone : Bool) := gap && !cutStone

theorem textualCase (c : Bool) :
    ((words.drop 9).take 9 = ["הא", "דאמר", "רב", "כהנא", "אבנים", "של", "קרנות", "חלולות", "היו"] ∧
     (words.drop 28).take 4 = ["אבנים", "שלמות", "אמר", "רחמנא"]) ∧
    (acceptable true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (gap cut : Bool) (g : gap = true) (u : cut = false) :
    ((words.drop 38).take 6 = ["ה\"נ", "דמחית", "מידי", "מתותיה", "ושקיל", "ליה"]) ∧
    (acceptable gap cut = true) := by
  refine ⟨by decide, ?_⟩
  simp [acceptable, g, u]

end Talmud.HollowCornersAndWholeStones
