import VerifiedTalmud.Catalog
/-! 39b:5. Model only the alternative explanation of Rabbi Eliezer’s ruling in this passage. A presumption is a premise of that argument. In the contrasting case a later statement alone cannot establish original intent under the proposed reading. -/
namespace Talmud.PresumptionOrRetrospectiveIntent
open Catalog

def words : List String := ["אי", "נמי", "ע\"כ", "לא", "קאמר", "ר\"א", "התם", "אלא", "גבי", "עובד", "כוכבים", "דסתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים", "אבל", "ישראל", "הוכיח", "סופו", "על", "תחלתו", "לא", "אמרינן"]

abbrev inferred (presumed retrospective later : Bool) := presumed || (retrospective && later)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 1 = ["ר\"א"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 11 = ["אי", "נמי", "ע\"כ", "לא", "קאמר", "ר\"א", "התם", "אלא", "גבי", "עובד", "כוכבים"]) ∧
    (inferred true false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 8 = ["אבל", "ישראל", "הוכיח", "סופו", "על", "תחלתו", "לא", "אמרינן"]) ∧
    (inferred false false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PresumptionOrRetrospectiveIntent
