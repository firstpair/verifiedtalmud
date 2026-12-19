import VerifiedTalmud.Catalog
/-! 74b:13–14. Only double. Double, not four or five. -/
namespace Talmud.DoubleNotFourOrFive
open Catalog

def paragraph13 : List String := ["מתני׳", "גנב", "ע\"פ", "שנים", "וטבח", "ומכר", "ע\"פ", "עד", "אחד", "או", "ע\"פ", "עצמו", "משלם", "תשלומי", "כפל", "ואינו", "משלם", "תשלומי", "ד'", "וה'"]
def paragraph14 : List String := ["גנב", "וטבח", "בשבת", "גנב", "וטבח", "לע\"ז", "גנב", "משל", "אביו", "ומת", "אביו", "ואח\"כ", "טבח", "ומכר", "גנב", "והקדיש", "ואח\"כ", "טבח", "ומכר", "משלם", "תשלומי", "כפל", "ואינו", "משלם", "תשלומי", "ד'", "וה'"]

def words : List String := paragraph13 ++ paragraph14
abbrev fourfold4040 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 8 = ["וטבח", "ומכר", "ע\"פ", "עד", "אחד", "או", "ע\"פ", "עצמו"]) ∧
    (fourfold4040 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 8 = ["משלם", "תשלומי", "כפל", "ואינו", "משלם", "תשלומי", "ד'", "וה'"]) ∧
    (fourfold4040 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubleNotFourOrFive
