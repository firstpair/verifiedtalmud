import VerifiedTalmud.Catalog
/-! 64a:1–2. The flag says whether one end round, one pointed. Impure. -/
namespace Talmud.SignsOfEggs
open Catalog

def paragraph1 : List String := ["עוברי", "דגים"]
def paragraph2 : List String := ["ותניא", "גבי", "ביצים", "אלו", "הן", "סימני", "ביצים", "כל", "שכודרת", "ועגולגולת", "ראשה", "אחד", "כד", "וראשה", "אחד", "חד", "טהורה", "ב'", "ראשיה", "כדין", "או", "ב'", "ראשיה", "חדין", "טמאין", "חלבון", "מבחוץ", "וחלמון", "מבפנים", "טהורה", "חלמון", "מבחוץ", "וחלבון", "מבפנים", "טמאה", "חלמון", "וחלבון", "מעורבין", "זה", "בזה", "בידוע", "שהיא", "ביצת", "השרץ"]

def words : List String := paragraph1 ++ paragraph2
abbrev pure4340 (oneRoundOnePointed : Bool) : Bool := oneRoundOnePointed

theorem textualCase  :
    ((words.drop 12).take 7 = ["ראשה", "אחד", "כד", "וראשה", "אחד", "חד", "טהורה"]) ∧
    (pure4340 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 8 = ["ב'", "ראשיה", "כדין", "או", "ב'", "ראשיה", "חדין", "טמאין"]) ∧
    (pure4340 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SignsOfEggs
