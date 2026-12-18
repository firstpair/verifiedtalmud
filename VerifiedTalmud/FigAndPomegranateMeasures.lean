import VerifiedTalmud.Catalog
/-! 4b:1–2. The measure for carrying. Holes in household vessels. -/
namespace Talmud.FigAndPomegranateMeasures
open Catalog

def paragraph1 : List String := ["תאנה", "כגרוגרת", "להוצאת", "שבת"]
def paragraph2 : List String := ["רמון", "כדתנן", "כל", "כלי", "בעלי", "בתים", "שיעורן", "כרימונים"]

def words : List String := paragraph1 ++ paragraph2
abbrev measure3155 (topic : String) : String := if topic == "carrying" then "dried fig" else "pomegranate"

theorem textualCase  :
    ((words.drop 0).take 4 = ["תאנה", "כגרוגרת", "להוצאת", "שבת"]) ∧
    (measure3155 "carrying" = "dried fig") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 8 = ["רמון", "כדתנן", "כל", "כלי", "בעלי", "בתים", "שיעורן", "כרימונים"]) ∧
    (measure3155 "vessels" = "pomegranate") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FigAndPomegranateMeasures
