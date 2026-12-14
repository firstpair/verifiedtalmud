import VerifiedTalmud.Catalog
/-! 32b:10. A true flag means the perforation followed the cutting of the windpipe. The lung is then treated as if already set in a basket. -/
namespace Talmud.LungAfterWindpipe
open Catalog

def words : List String := ["ומי", "אמר", "רבי", "שמעון", "בן", "לקיש", "הכי", "והאמר", "רבי", "שמעון", "בן", "לקיש", "שחט", "את", "הקנה", "ואח\"כ", "ניקבה", "הריאה", "כשרה", "אלמא", "כמאן", "דמנחא", "בדיקולא", "דמיא", "הכא", "נמי", "כמאן", "דמנחא", "בדיקולא", "דמיא"]

abbrev disqualifies (afterCut : Bool) := !afterCut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 3 = ["שחט", "את", "הקנה"]) ∧
    (disqualifies a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 4 = ["כמאן", "דמנחא", "בדיקולא", "דמיא"]) ∧
    (disqualifies a ≠ disqualifies b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LungAfterWindpipe
