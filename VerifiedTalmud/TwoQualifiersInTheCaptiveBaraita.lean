import VerifiedTalmud.Catalog
/-! 21b:21. Model the two textual qualifiers alone. Compare a hypothetical exclusion of married women with the baraita’s inclusion while retaining its time restriction. This is a scope comparison only. Keep the explanation about inclination separate from the condition on the time of seeing. Changing marital status does not change that condition. -/
namespace Talmud.TwoQualifiersInTheCaptiveBaraita
open Catalog

def words : List String := ["ת\"ר", "וראית", "בשביה", "בשעת", "שביה", "אשת", "ואפילו", "אשת", "איש", "יפת", "תואר", "לא", "דברה", "תורה", "אלא", "כנגד", "יצר", "הרע", "מוטב", "שיאכלו", "ישראל", "בשר"]

abbrev first1670 (during married : Bool) := during && !married
abbrev scope1670 (during _married : Bool) := during

theorem textualCase (d m : Bool) :
    ((words.drop 1).take 8 = ["וראית", "בשביה", "בשעת", "שביה", "אשת", "ואפילו", "אשת", "איש"]) ∧
    (first1670 d m ≠ scope1670 d m ↔ d = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (d m : Bool) :
    ((words.drop 3).take 2 = ["בשעת", "שביה"] ∧
     (words.drop 9).take 9 = ["יפת", "תואר", "לא", "דברה", "תורה", "אלא", "כנגד", "יצר", "הרע"]) ∧
    (scope1670 d m = scope1670 d (!m) ∧ scope1670 false m = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

end Talmud.TwoQualifiersInTheCaptiveBaraita
