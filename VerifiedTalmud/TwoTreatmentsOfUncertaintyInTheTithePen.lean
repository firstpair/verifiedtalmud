import VerifiedTalmud.Catalog
/-! 57a:15–16. Assume otherwise eligible animals. Both accept uncertainty. Only the second imports the sacrificial certainty condition. For Shimon ben Yehuda the repeated word transfers certainty. The sex itself makes no difference. -/
namespace Talmud.TwoTreatmentsOfUncertaintyInTheTithePen
open Catalog

def paragraph15 : List String := ["טומטום", "ואנדרוגינוס", "קסבר", "ספיקא", "הוא"]
def paragraph16 : List String := ["ר\"ש", "בן", "יהודה", "אומר", "קסבר", "ספיקא", "הוא", "מיעט", "רחמנא", "גבי", "קדשים", "זכר", "ודאי", "ונקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס", "מעשר", "נמי", "גמר", "תחת", "תחת", "מקדשים"]

def words : List String := paragraph15 ++ paragraph16
abbrev reporter := «rabbi-shimon-b-yehudah»
abbrev enters (transfer certain : Bool) := !transfer || certain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 5).take 3 = ["ר\"ש", "בן", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 0).take 5 = ["טומטום", "ואנדרוגינוס", "קסבר", "ספיקא", "הוא"] ∧
     (words.drop 5).take 7 = ["ר\"ש", "בן", "יהודה", "אומר", "קסבר", "ספיקא", "הוא"]) ∧
    (enters false c ≠ enters true c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 16).take 4 = ["זכר", "ודאי", "ונקבה", "ודאית"] ∧
     (words.drop 23).take 6 = ["מעשר", "נמי", "גמר", "תחת", "תחת", "מקדשים"]) ∧
    (reporter = «rabbi-shimon-b-yehudah» ∧ enters t true = true ∧ enters t false = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoTreatmentsOfUncertaintyInTheTithePen
