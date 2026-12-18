import VerifiedTalmud.Catalog
/-! 28b:13. The aligned comparison refers to Reish Lakish praising the scholar in the twenty-fourth row and Rav Nahman declining a requested eulogy at 28b:11–12. Use only these two examples. In this contrast the Babylonian example is Rav Nahman. The comparison reverses the expectation based on reputation and implies no general regional rule. -/
namespace Talmud.TheComparisonAfterTheTwoEulogies
open Catalog

def words : List String := ["תא", "חזי", "מה", "בין", "תקיפי", "דארעא", "דישראל", "לחסידי", "דבבל"]

abbrev commend1525 (isIsrael : Bool) := if isIsrael then «rabbi-shimon-b-lakish» else «rav-nachman-b-yaakov»
abbrev reputedGentle1525 (isIsrael : Bool) := !isIsrael
def inPassage (p : Person) : Bool := [«rabbi-shimon-b-lakish»,«rav-nachman-b-yaakov»].contains p

theorem textualCase (i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 9 = ["תא", "חזי", "מה", "בין", "תקיפי", "דארעא", "דישראל", "לחסידי", "דבבל"]) ∧
    (commend1525 i = «rabbi-shimon-b-lakish» ↔ reputedGentle1525 i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["תקיפי", "דארעא", "דישראל", "לחסידי", "דבבל"]) ∧
    (reputedGentle1525 i = true ↔ commend1525 i = «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheComparisonAfterTheTwoEulogies
