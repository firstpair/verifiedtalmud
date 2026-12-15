import VerifiedTalmud.Catalog
/-! 69b:12–14. Record later access to rabbinic and Torah teruma respectively. The second account values retaining the former despite a possible decree. In the first account use the weakened presumption from the preceding discussion. In the alternative account the evidence is only rabbinic. -/
namespace Talmud.TwoAccountsOfRetainedTerumaStatus
open Catalog

def paragraph12 : List String := ["ואלא", "מאי", "גדולה", "חזקה", "דמעיקרא", "אכול", "בתרומה", "דרבנן", "ולבסוף", "אכול", "בתרומה", "דאורייתא"]
def paragraph13 : List String := ["ואיבעית", "אימא", "לעולם", "השתא", "נמי", "בדרבנן", "אכול", "בדאורייתא", "לא", "אכול", "וכי", "מסקינן", "מתרומה", "ליוחסין", "מדאורייתא", "מדרבנן", "לא", "מסקינן"]
def paragraph14 : List String := ["אי", "הכי", "מאי", "גדולה", "חזקה", "דמעיקרא", "ליכא", "למיגזר", "משום", "תרומה", "דאורייתא", "לבסוף", "אף", "ע\"ג", "דאיכא", "למיגזר", "משום", "תרומה", "דאורייתא", "בדרבנן", "אכול", "בדאורייתא", "לא", "אכול"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev later (promotion : Bool) := (true,promotion)
abbrev lineageEvidence (torahLevel weak : Bool) := torahLevel && !weak

theorem textualCase (a : Bool) :
    ((words.drop 4).take 8 = ["דמעיקרא", "אכול", "בתרומה", "דרבנן", "ולבסוף", "אכול", "בתרומה", "דאורייתא"] ∧
     (words.drop 14).take 8 = ["לעולם", "השתא", "נמי", "בדרבנן", "אכול", "בדאורייתא", "לא", "אכול"]) ∧
    ((later a).1 = (later (!a)).1 ∧ (later a).2 ≠ (later (!a)).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    ((words.drop 26).take 4 = ["מדאורייתא", "מדרבנן", "לא", "מסקינן"] ∧
     (words.drop 49).take 5 = ["בדרבנן", "אכול", "בדאורייתא", "לא", "אכול"]) ∧
    (lineageEvidence true true = false ∧ lineageEvidence false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoAccountsOfRetainedTerumaStatus
