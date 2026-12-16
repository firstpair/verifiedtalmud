import VerifiedTalmud.Catalog
/-! 73a:18. Index the five connected courtyards from zero. Fix the mishnah’s arrangement with a courtyard eiruv and no alley partnership. For every participating courtyard, moving into the alley fails the permission test even though the local case passes. -/
namespace Talmud.TheFiveCourtyardsAndTheAlley
open Catalog

def words : List String := ["מתני׳", "חמש", "חצירות", "פתוחות", "זו", "לזו", "ופתוחות", "למבוי", "עירבו", "בחצירות", "ולא", "נשתתפו", "במבוי", "מותרין", "בחצירות", "ואסורין", "במבוי"]

abbrev local167 (court : Nat) := court < 5
abbrev allowed167 (court : Nat) (alley : Bool) := local167 court ∧ alley = false

theorem textualCase (c : Nat) :
    ((words.drop 1).take 7 = ["חמש", "חצירות", "פתוחות", "זו", "לזו", "ופתוחות", "למבוי"] ∧
     (words.drop 8).take 5 = ["עירבו", "בחצירות", "ולא", "נשתתפו", "במבוי"]) ∧
    (allowed167 c false ↔ c ≤ 4) := by
  refine ⟨by decide, ?_⟩
  simp [allowed167,local167]; omega

theorem consequence (c : Nat) :
    ((words.drop 13).take 4 = ["מותרין", "בחצירות", "ואסורין", "במבוי"]) ∧
    (local167 c → allowed167 c false ∧ ¬ allowed167 c true) := by
  refine ⟨by decide, ?_⟩
  simp [allowed167]

end Talmud.TheFiveCourtyardsAndTheAlley
