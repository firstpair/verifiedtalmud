import VerifiedTalmud.Catalog
/-! 34b:12. Read the reply with paragraphs ten and eleven. For intent aimed solely at a later rite, prohibition here depends on transferring intent between rites. Worship at the conclusion belongs to the current act. Reish Lakish can therefore reject transfer and still prohibit benefit here. -/
namespace Talmud.TheTimeSpecifiedForWorship
open Catalog

def words : List String := ["א\"ל", "תרמינך", "שעתך", "באומר", "בגמר", "זביחה", "הוא", "עובדה:"]

abbrev prohibited466 (direct later transfer : Bool) := direct || (later && transfer)

theorem textualCase (t : Bool) :
    ((words.drop 0).take 3 = ["א\"ל", "תרמינך", "שעתך"]) ∧
    (prohibited466 false true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l : Bool) :
    ((words.drop 3).take 5 = ["באומר", "בגמר", "זביחה", "הוא", "עובדה:"]) ∧
    (prohibited466 true l false = true ∧ prohibited466 false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheTimeSpecifiedForWorship
