import VerifiedTalmud.Catalog
/-! 100b:25–26. Assume equal shares of one yield measured in a common unit. The first flag records an instruction to cut immediately, the second a yield below a quarter-log per se’a. In that branch of the Gemara’s question the amount is irrelevant. -/
namespace Talmud.SweptOlivesDivision
open Catalog

def paragraph25 : List String := ["שטף", "נהר", "זיתיו", "ונתנם", "לתוך", "שדה", "חבירו", "זה", "אומר", "זיתי", "גדלו", "וזה", "אומר", "ארצי", "גדלה", "יחלוקו:"]
def paragraph26 : List String := ["גמ׳", "ה\"ד", "אי", "דאמר", "ליה", "קוץ", "לאלתר", "אפילו", "פחות", "מרביעית", "נמי", "לבעל", "הקרקע", "אי", "דאמר", "ליה", "כל", "אימת", "דבעית", "קוץ", "אפילו", "רביעית", "נמי", "לבעל", "זיתים"]

def words : List String := paragraph25 ++ paragraph26
abbrev landownerTakes (cutNow _small : Bool) := cutNow

theorem textualCase (a b t : Nat) :
    ((words.drop 15).take 1 = ["יחלוקו:"]) ∧
    (a = b → a + b = t → 2*a = t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c s : Bool) :
    ((words.drop 23).take 6 = ["אפילו", "פחות", "מרביעית", "נמי", "לבעל", "הקרקע"]) ∧
    (landownerTakes c s = landownerTakes c (!s)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.SweptOlivesDivision
