import VerifiedTalmud.Catalog
/-! 77a:14–15. The first flag marks that the paradigm cases involve a transgression, the second that the derived case does too. Both the High Priest’s forbidden union and the ḥalal’s birth involve transgression, so the rule transfers only to a case that also involves one. The first flag marks a father who is an Ammonite convert, the second an Israelite mother. Although his intercourse is a transgression, the daughter is fit for the priesthood; Ulla confirms this was the teaching. -/
namespace Talmud.CommonFactorOfTransgression
open Catalog

def paragraph14 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "עבירה"]
def paragraph15 : List String := ["דלמא", "ודאי", "בעמוני", "שנשא", "בת", "ישראל", "קאמרת", "אע\"ג", "דביאתו", "בעבירה", "בתו", "כשרה", "א\"ל", "אין"]

def words : List String := paragraph14 ++ paragraph15
abbrev derivable (paradigmsTransgress caseTransgresses : Bool) : Bool := !paradigmsTransgress || caseTransgresses
abbrev daughterFit (fatherAmmoniteConvert motherIsraelite : Bool) : Bool := !fatherAmmoniteConvert || motherIsraelite

theorem textualCase (c : Bool) :
    ((words.drop 4).take 5 = ["שכן", "יש", "בהן", "צד", "עבירה"]) ∧
    (derivable true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    ((words.drop 19).take 2 = ["בתו", "כשרה"]) ∧
    (daughterFit a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CommonFactorOfTransgression
