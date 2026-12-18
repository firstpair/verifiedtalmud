import VerifiedTalmud.Catalog
/-! 61b:11–13. Count days. Beit Shammai derive from the woman who bore a daughter, Beit Hillel from the shorter period. The menstruant’s seven days give one week. -/
namespace Talmud.OneWeekOrTwo
open Catalog

def paragraph11 : List String := ["גמ׳", "מ\"ט", "דב\"ש", "גמרי", "מיולדת", "נקבה", "ובית", "הלל", "גמרי", "מיולדת", "זכר"]
def paragraph12 : List String := ["וב\"ה", "נמי", "נגמרו", "מיולדת", "נקבה", "אי", "מיולדת", "גמרי", "לה", "הכי", "נמי", "אלא", "ב\"ה", "מנדה", "גמרי", "לה"]
def paragraph13 : List String := ["במאי", "קמיפלגי", "מר", "סבר", "מידי", "דשכיח", "ממידי", "דשכיח", "ומר", "סבר", "מידי", "דהוא", "גרים", "לה", "ממידי", "דהוא", "גרים", "לה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev days2240 (shammai : Bool) : Nat := if shammai then 14 else 7

theorem textualCase  :
    ((words.drop 1).take 5 = ["מ\"ט", "דב\"ש", "גמרי", "מיולדת", "נקבה"]) ∧
    (days2240 true = 14 ∧ days2240 false = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["אלא", "ב\"ה", "מנדה", "גמרי", "לה"]) ∧
    (days2240 false / 7 = 1 ∧ days2240 true / 7 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWeekOrTwo
