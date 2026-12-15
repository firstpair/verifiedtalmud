import VerifiedTalmud.Catalog
/-! 107a:11–12. Model only the lower bound for voluntary wine, leaving other quantity rules separate. Use natural subtraction and measure the addition above the minimum. -/
namespace Talmud.MinimumOfVoluntaryWine
open Catalog

def paragraph11 : List String := ["גמ׳", "תנו", "רבנן", "(במדבר", "טו,", "יג)", "אזרח", "מלמד", "שמתנדבין", "יין", "וכמה", "שלשה", "לוגין"]
def paragraph12 : List String := ["ומנין", "שאם", "רצה", "להוסיף", "יוסיף", "תלמוד", "לומר", "יהיה", "יכול", "יפחות", "תלמוד", "לומר", "ככה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev wineFloor (logs : Nat) := 3 ≤ logs

theorem textualCase (n k : Nat) :
    ((words.drop 6).take 7 = ["אזרח", "מלמד", "שמתנדבין", "יין", "וכמה", "שלשה", "לוגין"] ∧
     (words.drop 14).take 4 = ["שאם", "רצה", "להוסיף", "יוסיף"]) ∧
    (wineFloor (3+n) ∧ (wineFloor n → wineFloor (n+k))) := by
  refine ⟨by decide, ?_⟩
  unfold wineFloor
  omega

theorem consequence (n k : Nat) :
    ((words.drop 21).take 5 = ["יכול", "יפחות", "תלמוד", "לומר", "ככה:"]) ∧
    (wineFloor (3+n-k) ↔ k ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold wineFloor
  omega

end Talmud.MinimumOfVoluntaryWine
