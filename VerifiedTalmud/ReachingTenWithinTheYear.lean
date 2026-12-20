import VerifiedTalmud.Catalog
/-! 21a:1, 21a:5. Three daughters bearing two each yield only nine counted descendants. One extra would suffice. The answer distinguishes a prior discharge from a definite birth and rejects counting another delivery by this mother within the year. The discussion of Rabbi Shimon’s observation first considers Ze’eiri and then calendar issues. The last reading varies admission of an underage animal. At nine other qualifying animals, only an immature tenth makes this policy decisive. -/
namespace Talmud.ReachingTenWithinTheYear
open Catalog

def paragraph1 : List String := ["לימא", "קסבר", "מטנפת", "אינה", "חוזרת", "ויולדת", "בתוך", "שנתה", "אם", "תימצי", "לומר", "מטנפת", "חוזרת", "ויולדת", "בתוך", "שנתה", "יולדת", "ודאי", "אינה", "חוזרת", "ויולדת", "בתוך", "שנתה:"]
def paragraph5 : List String := ["ואב\"א", "דכ\"ע", "אמרינן", "מקצת", "היום", "ככולו", "והכא", "במחוסר", "זמן", "נכנס", "לדיר", "להתעשר", "קמיפלגי"]
def context21ap2 : List String := ["אמר", "רבי", "שמעון", "אני", "ראיתי", "גדייה", "כו':", "מאי", "איכא", "בין", "תנא", "קמא", "לרבי", "שמעון", "איכא", "בינייהו", "דזעירי"]
def context20bp8 : List String := ["ת\"ר", "גדייה", "שילדה", "שלש", "בנות", "וכל", "בנותיה", "ילדו", "שלש", "שלש", "כולן", "נכנסות", "לדיר", "להתעשר", "א\"ר", "שמעון", "אני", "ראיתי", "שעישרה", "בתוך", "שנתה", "למה", "לי", "למיתני", "שלש", "שלש", "תוליד", "חד", "מינייהו", "תלת", "ואינך", "תרתי", "תרתי"]
def context20bp9 : List String := ["איידי", "דאיכא", "חדא", "דלא", "סגיא", "בלא", "שלש", "תנא", "כולהו", "דילדו", "שלש", "שלש", "ולמה", "לי", "למיתני", "שלש", "כלל", "לילדו", "כולהו", "תרתי", "ותיהדר", "איהי", "ותוליד", "בהדיהן"]
def context21ap4 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "אינה", "יולדת", "למקוטעין", "והכא", "במקצת", "היום", "ככולו", "קמיפלגי", "לתנא", "קמא", "לא", "אמרינן", "מקצת", "היום", "ככולו", "לרבי", "שמעון", "אמרי'", "מקצת", "היום", "ככולו"]
def words : List String := paragraph1 ++ paragraph5

def countYoung (extra : Nat) := 3 + 3*2 + extra
def pen (mature admitYoung : Bool) (others : Nat) :=
  if mature || admitYoung then others+1 else others

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context21ap2.drop 0).take 3 = ["אמר", "רבי", "שמעון"]) else
  if p = «zeiri» then decide ((context21ap2.drop 16).take 1 = ["דזעירי"]) else
  false

theorem shortfall (extra : Nat) :
    ((context20bp8.drop 1).take 4 = ["גדייה", "שילדה", "שלש", "בנות"] ∧
     (context20bp9.drop 17).take 7 = ["לילדו", "כולהו", "תרתי", "ותיהדר", "איהי", "ותוליד", "בהדיהן"] ∧
     (words.drop 2).take 6 = ["מטנפת", "אינה", "חוזרת", "ויולדת", "בתוך", "שנתה"] ∧
     (words.drop 16).take 7 = ["יולדת", "ודאי", "אינה", "חוזרת", "ויולדת", "בתוך", "שנתה:"]) ∧
    ((10 ≤ countYoung extra ↔ 1 ≤ extra) ∧ countYoung 0 = 9) := by
  refine ⟨by decide, ?_⟩
  unfold countYoung
  omega

theorem entry (mature : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «zeiri» = true ∧
     (context21ap4.drop 8).take 4 = ["במקצת", "היום", "ככולו", "קמיפלגי"] ∧
     (words.drop 24).take 5 = ["דכ\"ע", "אמרינן", "מקצת", "היום", "ככולו"] ∧
     (words.drop 30).take 6 = ["במחוסר", "זמן", "נכנס", "לדיר", "להתעשר", "קמיפלגי"]) ∧
    (pen mature true 9 ≠ pen mature false 9 ↔ mature = false) := by
  refine ⟨by decide, ?_⟩
  cases mature <;> decide

end Talmud.ReachingTenWithinTheYear
