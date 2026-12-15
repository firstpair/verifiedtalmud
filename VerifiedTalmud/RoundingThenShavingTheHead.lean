import VerifiedTalmud.Catalog
/-! 58a:3–4. The first flag marks that the whole head was finished, the second that he rounded first. Rava says rounding the whole head is not called rounding: shaving it at once is exempt, so rounding first and then shaving it all is exempt too. The first flag marks that both can be kept, the second that they conflict. If both can be kept, that is best; otherwise the positive mitzva overrides the prohibition. -/
namespace Talmud.RoundingThenShavingTheHead
open Catalog

def paragraph3 : List String := ["אמר", "רבא", "דכ\"ע", "הקפת", "כל", "הראש", "לא", "שמה", "הקפה", "וכי", "אתא", "קרא", "כגון", "שהקיף", "ולבסוף", "גילח", "כיון", "דאילו", "גלחיה", "בחד", "זימנא", "לא", "מיחייב", "כי", "הקיף", "ולבסוף", "גילח", "נמי", "לא", "מיחייב"]
def paragraph4 : List String := ["ומי", "כתב", "קרא", "הכי", "והאמר", "ריש", "לקיש", "כל", "מקום", "שאתה", "מוצא", "עשה", "ול\"ת", "אם", "אתה", "יכול", "לקיים", "את", "שניהם", "מוטב", "ואם", "לאו", "יבוא", "עשה", "וידחה", "את", "ל\"ת"]

def words : List String := paragraph3 ++ paragraph4
abbrev liableRounding (completedWholeHead roundedFirst : Bool) : Bool := !completedWholeHead && roundedFirst
abbrev positiveOverrides (canKeepBoth conflict : Bool) : Bool := conflict && !canKeepBoth

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 34).take 3 = ["והאמר", "ריש", "לקיש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 6 = ["הקפת", "כל", "הראש", "לא", "שמה", "הקפה"]) ∧
    (liableRounding true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 43).take 7 = ["אם", "אתה", "יכול", "לקיים", "את", "שניהם", "מוטב"]) ∧
    (positiveOverrides true c = false ∧ positiveOverrides false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RoundingThenShavingTheHead
