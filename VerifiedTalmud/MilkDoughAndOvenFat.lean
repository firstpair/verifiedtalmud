import VerifiedTalmud.Catalog
/-! 91a:8. Milk already kneaded into the dough independently bars the entire loaf in this teaching. Consider fresh plain dough after the oven was smeared. Heating the empty oven first clears this impediment. -/
namespace Talmud.MilkDoughAndOvenFat
open Catalog

def words : List String := ["בעו", "מינאי", "מהו", "ללוש", "את", "העיסה", "בחלב", "ופשטי", "להו", "לאיסורא", "כהלכתא", "דתניא", "אין", "לשין", "את", "העיסה", "בחלב", "ואם", "לש", "כל", "הפת", "כולה", "אסורה", "מפני", "הרגל", "עבירה", "כיוצא", "בו", "אין", "טשין", "את", "התנור", "באליה", "ואם", "טש", "כל", "הפת", "כולה", "אסורה", "עד", "שיסיק", "את", "התנור"]

abbrev barred520 (milk grease reheated : Bool) := milk || (grease && !reheated)

theorem textualCase (g h : Bool) :
    ((words.drop 17).take 9 = ["ואם", "לש", "כל", "הפת", "כולה", "אסורה", "מפני", "הרגל", "עבירה"]) ∧
    (barred520 true g h = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 33).take 10 = ["ואם", "טש", "כל", "הפת", "כולה", "אסורה", "עד", "שיסיק", "את", "התנור"]) ∧
    (barred520 false true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MilkDoughAndOvenFat
