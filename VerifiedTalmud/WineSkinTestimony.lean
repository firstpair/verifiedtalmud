import VerifiedTalmud.Catalog
/-! 32a:9–10. A true flag means drinking and a false flag other benefit. The flag separates the son from the rest of the group. The alternative answer, that two different witnesses are meant, is not modeled. -/
namespace Talmud.WineSkinTestimony
open Catalog

def paragraph9 : List String := ["ולא", "הודו", "לו:", "ורמינהי", "יין", "הבא", "ברוקבאות", "של", "עובדי", "כוכבים", "אסור", "בשתיה", "ומותר", "בהנאה", "העיד", "שמעון", "בן", "גודע", "לפני", "בנו", "של", "ר\"ג", "על", "ר\"ג", "ששתה", "ממנו", "בעכו", "והודו", "לו"]
def paragraph10 : List String := ["מאי", "לא", "הודו", "לו", "דקאמר", "התם", "כל", "סייעתו", "אבל", "בנו", "מודי", "ליה", "איבעית", "אימא", "גודא", "לחוד", "וגודע", "לחוד:"]

def words : List String := paragraph9 ++ paragraph10
abbrev allowed (drinking : Bool) := !drinking
abbrev agreed (son : Bool) := son

theorem textualCase (d : Bool) :
    ((words.drop 10).take 4 = ["אסור", "בשתיה", "ומותר", "בהנאה"]) ∧
    (allowed d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    ((words.drop 35).take 6 = ["כל", "סייעתו", "אבל", "בנו", "מודי", "ליה"]) ∧
    (agreed s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WineSkinTestimony
