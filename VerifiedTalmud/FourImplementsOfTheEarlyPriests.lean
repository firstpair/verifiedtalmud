import VerifiedTalmud.Catalog
/-! 30b:2. Distinguish the keys by their different modes of use. Count the basket and jug once each. The key labels distinguish the indirect arm access from direct opening without specifying key geometry. -/
namespace Talmud.FourImplementsOfTheEarlyPriests
open Catalog

def words : List String := ["מי", "שזכה", "בדישון", "מזבח", "הפנימי", "ובדישון", "המנורה", "היו", "מקדימין", "וד'", "כלים", "בידם", "הטני", "והכוז", "ושני", "מפתחות", "הטני", "דומה", "לתרקב", "של", "זהב", "מחזיק", "קביים", "וחצי", "והכוז", "דומה", "לקיתון", "גדול", "של", "זהב", "ושתי", "מפתחות", "אחד", "שהיא", "יורד", "באמת", "השחי", "ואחד", "שהוא", "פותח", "כיון"]

inductive Tool where | basket | jug | bentKey | straightKey deriving DecidableEq
abbrev carried := [Tool.basket,.jug,.bentKey,.straightKey]
abbrev key (t : Tool) := t = .bentKey ∨ t = .straightKey

theorem textualCase  :
    ((words.drop 10).take 6 = ["כלים", "בידם", "הטני", "והכוז", "ושני", "מפתחות"]) ∧
    (carried.Nodup ∧ carried.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Tool) :
    ((words.drop 30).take 11 = ["ושתי", "מפתחות", "אחד", "שהיא", "יורד", "באמת", "השחי", "ואחד", "שהוא", "פותח", "כיון"]) ∧
    (t ∈ carried.drop 2 ↔ key t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FourImplementsOfTheEarlyPriests
