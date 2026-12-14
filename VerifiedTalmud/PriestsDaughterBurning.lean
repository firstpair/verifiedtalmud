import VerifiedTalmud.Catalog
/-! 50b:10–11. The first flag selects Rabbi Shimon’s view, the second marks a married woman. For the Rabbis only the married daughter leaves the general rule for burning. Rabbi Yoḥanan’s saying is explained as teaching that both leave for burning on Rabbi Shimon’s view, because he ranks burning as the harsher death. -/
namespace Talmud.PriestsDaughterBurning
open Catalog

def paragraph10 : List String := ["מרגלא", "בפומיה", "דרבי", "יוחנן", "נערה", "המאורסה", "בת", "כהן", "שזינתה", "בסקילה", "ר\"ש", "אומר", "בשריפה", "זינתה", "מאביה", "בסקילה", "ר\"ש", "אומר", "בשריפה"]
def paragraph11 : List String := ["מאי", "קמ\"ל", "לרבנן", "נשואה", "יצאה", "לשריפה", "ולא", "ארוסה", "לר'", "שמעון", "אחת", "ארוסה", "ואחת", "נשואה", "יצאה", "לשריפה", "וטעמא", "מאי", "משום", "דלרבנן", "סקילה", "חמורה", "לר'", "שמעון", "שריפה", "חמורה"]

def words : List String := paragraph10 ++ paragraph11
abbrev burned (shimon married : Bool) := shimon || married

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דרבי", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 2 = ["לר'", "שמעון"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 6 = ["נערה", "המאורסה", "בת", "כהן", "שזינתה", "בסקילה"]) ∧
    (burned false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 6 = ["אחת", "ארוסה", "ואחת", "נשואה", "יצאה", "לשריפה"]) ∧
    (burned true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PriestsDaughterBurning
