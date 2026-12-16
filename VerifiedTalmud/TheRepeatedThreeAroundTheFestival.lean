import VerifiedTalmud.Catalog
/-! 6a:7. The numeral is repeated while the time words switch from before to after. Three slots can contain the day and two others or three others. Parallel phrasing therefore permits the asymmetry suggested in the reply. -/
namespace Talmud.TheRepeatedThreeAroundTheFestival
open Catalog

def words : List String := ["איידי", "דתנא", "שלשה", "לפניהם", "תנא", "נמי", "שלשה", "לאחריהם"]

abbrev span119 (includeDay : Bool) := if includeDay then 2 + 1 else 3 + 0

theorem textualCase  :
    ((words.drop 0).take 8 = ["איידי", "דתנא", "שלשה", "לפניהם", "תנא", "נמי", "שלשה", "לאחריהם"]) ∧
    (words[2]? = words[6]? ∧ words[3]? ≠ words[7]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 2).take 2 = ["שלשה", "לפניהם"] ∧
     (words.drop 6).take 2 = ["שלשה", "לאחריהם"]) ∧
    (span119 b = 3 ∧ span119 b = span119 (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheRepeatedThreeAroundTheFestival
