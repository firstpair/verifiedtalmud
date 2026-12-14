import VerifiedTalmud.Catalog
/-! 30b:17–18. For the listed household changes, compare Rabbi Meir with the anonymous rule. The input records whether the original household was that of a ḥaver. Two transitions are compared. Only the anonymous rule distinguishes different origins. -/
namespace Talmud.MeirHouseholdTransition
open Catalog

def paragraph17 : List String := ["תנו", "רבנן", "אשת", "עם", "הארץ", "שנשאת", "לחבר", "וכן", "בתו", "של", "עם", "הארץ", "שנשאת", "לחבר", "וכן", "עבדו", "של", "עם", "הארץ", "שנמכר", "לחבר", "כולן", "צריכין", "לקבל", "דברי", "חבירות", "בתחלה", "אבל", "אשת", "חבר", "שנשאת", "לעם", "הארץ", "וכן", "בתו", "של", "חבר", "שנשאת", "לעם", "הארץ", "וכן", "עבדו", "של", "חבר", "שנמכר", "לעם", "הארץ", "אין", "צריכין", "לקבל", "דברי", "חבירות", "בתחלה"]
def paragraph18 : List String := ["ר\"מ", "אומר", "אף", "הן", "צריכין", "לקבל", "עליהן", "דברי", "חבירות", "לכתחלה", "ר\"ש", "בן", "אלעזר", "אומר", "משום", "ר\"מ", "מעשה", "באשה", "אחת", "שנשאת", "לחבר", "והיתה", "קומעת", "לו", "תפילין", "על", "ידו", "נשאת", "לעם", "הארץ", "והיתה", "קושרת", "לו", "קשרי", "מוכס", "על", "ידו:"]

def words : List String := paragraph17 ++ paragraph18
abbrev acceptAgain (p : Person) (fromAssociate : Bool) := decide (p = «rabbi-meir») || !fromAssociate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 53).take 1 = ["ר\"מ"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 63).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (origin : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 21).take 6 = ["כולן", "צריכין", "לקבל", "דברי", "חבירות", "בתחלה"] ∧
     (words.drop 53).take 10 = ["ר\"מ", "אומר", "אף", "הן", "צריכין", "לקבל", "עליהן", "דברי", "חבירות", "לכתחלה"]) ∧
    (acceptAgain «rabbi-meir» origin ≠ (!origin) ↔ origin = true) := by
  refine ⟨by decide, ?_⟩
  cases origin <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 47).take 6 = ["אין", "צריכין", "לקבל", "דברי", "חבירות", "בתחלה"] ∧
     (words.drop 63).take 6 = ["ר\"ש", "בן", "אלעזר", "אומר", "משום", "ר\"מ"]) ∧
    ((acceptAgain «rabbi-meir» a = acceptAgain «rabbi-meir» b ∧ (!a) ≠ (!b)) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MeirHouseholdTransition
