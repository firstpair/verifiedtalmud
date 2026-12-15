import VerifiedTalmud.Catalog
/-! 83a:14–15. Use twenty-fifths of an egg so both increases are exact. Begin with 144 eggs for the wilderness measure. Compare the whole egg counts quoted in the objection and retain the exact positive remainder separately. -/
namespace Talmud.CompoundingTheTwoSeahIncreases
open Catalog

def paragraph14 : List String := ["ת\"ר", "סאה", "ירושלמית", "יתירה", "על", "מדברית", "שתות", "ושל", "ציפורית", "יתירה", "על", "ירושלמית", "שתות", "נמצאת", "של", "ציפורית", "יתירה", "על", "מדברית", "שליש"]
def paragraph15 : List String := ["שליש", "דמאן", "אילימא", "שליש", "דמדברית", "מכדי", "שליש", "דמדברית", "כמה", "הוי", "ארבעין", "ותמניא", "ואילו", "עודפא", "שיתין", "ותלת"]

def words : List String := paragraph14 ++ paragraph15
abbrev larger (n : Nat) := n * 6 / 5
abbrev desert : Nat := 144 * 25
abbrev jerusalem := larger desert
abbrev tzippori := larger jerusalem

theorem textualCase  :
    ((words.drop 1).take 12 = ["סאה", "ירושלמית", "יתירה", "על", "מדברית", "שתות", "ושל", "ציפורית", "יתירה", "על", "ירושלמית", "שתות"]) ∧
    (6 * (jerusalem - desert) = jerusalem ∧ 6 * (tzippori - jerusalem) = tzippori) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 2 = ["שליש", "דמאן"] ∧
     (words.drop 30).take 6 = ["ארבעין", "ותמניא", "ואילו", "עודפא", "שיתין", "ותלת"]) ∧
    (desert / 3 = 48 * 25 ∧ (tzippori - desert) / 25 = 63 ∧ (tzippori - desert) % 25 = 9 ∧ desert / 3 < tzippori - desert) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompoundingTheTwoSeahIncreases
