import VerifiedTalmud.Catalog
/-! 59a:7. Restrict to widowhood and maturity under the stated high-priest marriage rules. The exception addresses maturity alone. Elazar is identified here as the Mishnaic sage on the basis of the Mishnah setting. A widow remains excluded by both readings regardless of the maturity flag. -/
namespace Talmud.EleazarShimonWidowCases
open Catalog

def words : List String := ["מתני׳", "כהן", "גדול", "לא", "ישא", "אלמנה", "בין", "אלמנה", "מן", "האירוסין", "בין", "אלמנה", "מן", "הנשואין", "ולא", "ישא", "את", "הבוגרת", "ר'", "אלעזר", "ור'", "שמעון", "מכשירין", "בבוגרת", "[ולא", "ישא", "את", "מוכת", "עץ]:"]

abbrev initialRule (widow mature : Bool) := !widow && !mature
abbrev exceptionRule (widow _mature : Bool) := !widow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 19).take 1 = ["אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 21).take 1 = ["שמעון"]) else
  false

theorem textualCase (w m : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 8 = ["בין", "אלמנה", "מן", "האירוסין", "בין", "אלמנה", "מן", "הנשואין"] ∧
     (words.drop 18).take 6 = ["ר'", "אלעזר", "ור'", "שמעון", "מכשירין", "בבוגרת"]) ∧
    (initialRule w m ≠ exceptionRule w m ↔ w = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 5 = ["כהן", "גדול", "לא", "ישא", "אלמנה"] ∧
     (words.drop 14).take 4 = ["ולא", "ישא", "את", "הבוגרת"]) ∧
    (initialRule true m = false ∧ exceptionRule true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EleazarShimonWidowCases
