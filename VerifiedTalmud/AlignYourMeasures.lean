import VerifiedTalmud.Catalog
/-! 72a:11–12. The flags record treating the day like the preceding one for impurity and for the offering. The reply accepts a mismatch only in the direction of stringency. A stringency applies if either ground does. -/
namespace Talmud.AlignYourMeasures
open Catalog

def paragraph11 : List String := ["ועוד", "מדבריכם", "אתם", "נושכין", "שאתם", "אומרין", "טבלה", "יום", "שלאחריו", "ושמשה", "ואח\"כ", "ראתה", "מטמא", "משכב", "ומושב", "ופטורה", "מן", "הקרבן", "אף", "אתם", "השוו", "מדותיכם", "אם", "שיוה", "לו", "לטומאה", "ישוה", "לו", "לקרבן"]
def paragraph12 : List String := ["ואם", "לא", "שיוה", "לו", "לקרבן", "לא", "ישוה", "לו", "לטומאה", "אלא", "להחמיר", "ולא", "להקל", "הכא", "נמי", "להחמיר", "ולא", "להקל"]

def words : List String := paragraph11 ++ paragraph12
abbrev aligned (impurity offering : Bool) := impurity == offering
abbrev strict (a b : Bool) := a || b

theorem textualCase (i o : Bool) :
    ((words.drop 12).take 6 = ["מטמא", "משכב", "ומושב", "ופטורה", "מן", "הקרבן"] ∧
     (words.drop 18).take 4 = ["אף", "אתם", "השוו", "מדותיכם"]) ∧
    (aligned i o = true ↔ i = o) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 38).take 4 = ["אלא", "להחמיר", "ולא", "להקל"]) ∧
    (strict a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AlignYourMeasures
