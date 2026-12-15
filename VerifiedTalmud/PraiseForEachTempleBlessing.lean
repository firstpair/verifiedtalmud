import VerifiedTalmud.Catalog
/-! 63a:3–5. Count amen and the special praise separately, assuming one response per blessing as explained below. Compare response counts for any finite sequence, treating the empty sequence as requiring no response. -/
namespace Talmud.PraiseForEachTempleBlessing
open Catalog

def paragraph3 : List String := ["כל", "חותמי", "ברכות", "שבמקדש", "וכו':"]
def paragraph4 : List String := ["כל", "כך", "למה", "לפי", "שאין", "עונין", "אמן", "במקדש", "ומנין", "שאין", "עונין", "אמן", "במקדש", "שנאמר", "(נחמיה", "ט,", "ה)", "קומו", "ברכו", "את", "ה'", "אלהיכם", "מן", "העולם", "עד", "העולם", "ואומר", "(נחמיה", "ט,", "ה)", "ויברכו", "(את)", "שם", "כבודך", "ומרומם", "על", "כל", "ברכה", "ותהלה"]
def paragraph5 : List String := ["יכול", "כל", "הברכות", "כולן", "תהא", "להן", "תהלה", "אחת", "ת\"ל", "ומרומם", "על", "כל", "ברכה", "ותהלה", "על", "כל", "ברכה", "וברכה", "תן", "לו", "תהלה:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev responses (temple : Bool) (n : Nat) := if temple then (0,n) else (n,0)
abbrev singlePraise (n : Nat) := if n = 0 then 0 else 1

theorem textualCase (n : Nat) :
    ((words.drop 8).take 5 = ["לפי", "שאין", "עונין", "אמן", "במקדש"]) ∧
    (0 < n → (responses true n).1 = 0 ∧ 0 < (responses true n).2) := by
  refine ⟨by decide, ?_⟩
  simp [responses]

theorem consequence (n : Nat) :
    ((words.drop 44).take 8 = ["יכול", "כל", "הברכות", "כולן", "תהא", "להן", "תהלה", "אחת"] ∧
     (words.drop 58).take 7 = ["על", "כל", "ברכה", "וברכה", "תן", "לו", "תהלה:"]) ∧
    (singlePraise n < (responses true n).2 ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [singlePraise, responses]; split <;> omega

end Talmud.PraiseForEachTempleBlessing
