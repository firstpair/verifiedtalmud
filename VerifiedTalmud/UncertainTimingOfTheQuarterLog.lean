import VerifiedTalmud.Catalog
/-! 71a:16. Read Rabbi Elazar son of Rabbi Yehuda without adding a place name. Flags denote possible timings of the full measure, independently of the duration of the flow. Formalize the three uncertainties in this description alone. No ruling on other combinations is inferred. -/
namespace Talmud.UncertainTimingOfTheQuarterLog
open Catalog

def words : List String := ["דתניא", "איזהו", "דם", "תבוסה", "פירש", "ר\"א", "ברבי", "יהודה", "הרוג", "שיצא", "ממנו", "דם", "בין", "בחייו", "בין", "במותו", "ספק", "בחייו", "יצא", "ספק", "במותו", "יצא", "ספק", "בחייו", "ובמותו", "זהו", "דם", "תבוסה"]

abbrev uncertain (before after mixed : Bool) := before && after && mixed

theorem textualCase (b a : Bool) :
    ((words.drop 4).take 4 = ["פירש", "ר\"א", "ברבי", "יהודה"] ∧
     (words.drop 16).take 6 = ["ספק", "בחייו", "יצא", "ספק", "במותו", "יצא"]) ∧
    (uncertain b a false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (b a : Bool) :
    ((words.drop 22).take 6 = ["ספק", "בחייו", "ובמותו", "זהו", "דם", "תבוסה"]) ∧
    (uncertain b a true = true ↔ b = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.UncertainTimingOfTheQuarterLog
