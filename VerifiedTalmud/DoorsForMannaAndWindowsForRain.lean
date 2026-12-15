import VerifiedTalmud.Catalog
/-! 100b:1. Classify the actual words of the reward and punishment quotations. True denotes doors and false windows. Assign each image a symbolic rank. Assume the same ranking applies to the attributes illustrated. No dimensions or counts are specified. -/
namespace Talmud.DoorsForMannaAndWindowsForRain
open Catalog

def words : List String := ["הוי", "אומר", "מדה", "טובה", "מרובה", "ממדת", "פורענות", "במדה", "טובה", "כתיב", "(תהלים", "עח,", "כג)", "ויצו", "שחקים", "ממעל", "ודלתי", "שמים", "פתח", "וימטר", "עליהם", "מן", "לאכול", "ובמידת", "פורענות", "הוא", "אומר", "(בראשית", "ז,", "יא)", "וארובות", "השמים", "נפתחו"]

abbrev imageAt (i : Nat) := if words[i]! = "ודלתי" then some true else if words[i]! = "וארובות" then some false else none
abbrev measure (door window i : Nat) := if imageAt i = some true then door else window

theorem textualCase  :
    ((words.drop 16).take 3 = ["ודלתי", "שמים", "פתח"] ∧
     (words.drop 30).take 3 = ["וארובות", "השמים", "נפתחו"]) ∧
    (imageAt 16 = some true ∧ imageAt 30 = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d w : Nat) :
    ((words.drop 2).take 5 = ["מדה", "טובה", "מרובה", "ממדת", "פורענות"]) ∧
    (measure d w 16 > measure d w 30 ↔ w < d) := by
  refine ⟨by decide, ?_⟩
  have h : imageAt 16 = some true := by decide
  have k : imageAt 30 = some false := by decide
  simp [measure, h, k]

end Talmud.DoorsForMannaAndWindowsForRain
