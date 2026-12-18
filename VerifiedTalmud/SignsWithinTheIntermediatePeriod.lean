import VerifiedTalmud.Catalog
/-! 48b:14. Rabbi Yehuda at 48b:9 treats signs in the interval as effective. The prior flag denotes independently established majority. Compare positive and negative reports. The power to resolve an otherwise open status explains the restriction on reliance during this interval. -/
namespace Talmud.SignsWithinTheIntermediatePeriod
open Catalog

def words : List String := ["תוך", "הפרק", "אין", "נשים", "בודקות", "אותן", "קסבר", "תוך", "הפרק", "כלאחר", "הפרק", "(דמי)"]

def context48bp9 : List String := ["רבי", "יהודה", "אומר", "לפני", "הפרק", "ולאחר", "הפרק", "נשים", "בודקות", "אותן", "תוך", "הפרק", "אין", "נשים", "בודקות", "אותן", "שאין", "משיאין", "ספקות", "על", "פי", "נשים", "ר\"ש", "אומר", "אף", "תוך", "הפרק", "נשים", "בודקות", "אותן", "ונאמנת", "אשה", "להחמיר", "אבל", "לא", "להקל"]
abbrev decisive2014 (signs count prior : Bool) := prior || (signs && count)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context48bp9.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 5 = ["תוך", "הפרק", "כלאחר", "הפרק", "(דמי)"]) ∧
    (decisive2014 s true p ≠ decisive2014 s false p ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (k p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["תוך", "הפרק", "אין", "נשים", "בודקות", "אותן"]) ∧
    (decisive2014 true k p ≠ decisive2014 false k p ↔ k = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases p <;> decide

end Talmud.SignsWithinTheIntermediatePeriod
