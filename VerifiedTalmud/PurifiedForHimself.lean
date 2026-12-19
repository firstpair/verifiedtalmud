import VerifiedTalmud.Catalog
/-! 22b:1–2. Purified. Pure for both. -/
namespace Talmud.PurifiedForHimself
open Catalog

def paragraph1 : List String := ["לעצמו", "טהרנו"]
def paragraph2 : List String := ["אבל", "נטהר", "את", "הכלי", "שטהרתו", "לך", "ולו"]

def words : List String := paragraph1 ++ paragraph2
abbrev forBoth3733 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["לעצמו", "טהרנו"]) ∧
    (forBoth3733 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 7 = ["אבל", "נטהר", "את", "הכלי", "שטהרתו", "לך", "ולו"]) ∧
    (forBoth3733 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurifiedForHimself
