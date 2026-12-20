import VerifiedTalmud.Catalog
/-! 76b:15. Use only whole bundles of the quantities given. For n bundles of five Jerusalem se’a, six wilderness se’a per bundle give two ephahs each. Cross-multiply to preserve the exact ratio. Use thirds of a tenth of an ephah. For one bundle each unleavened kind receives ten third-units. A full tenth for each leavened loaf and one third per unleavened loaf account for all the flour. -/
namespace Talmud.FiveJerusalemMeasures
open Catalog

def words : List String := ["מתני׳", "התודה", "היתה", "באה", "חמש", "סאין", "ירושלמיות", "שהן", "שש", "מדבריות", "שתי", "איפות", "האיפה", "שלש", "סאין", "עשרים", "עשרון", "עשרה", "לחמץ", "ועשרה", "למצה"]
def context77ap1 : List String := ["עשרה", "לחמץ", "עשרון", "לחלה", "ועשרה", "למצה", "ובמצה", "שלש", "מינין", "חלות", "רקיקין", "ורבוכה", "נמצאו", "שלשה", "עשרונים", "ושליש", "לכל", "מין", "ומין", "ושלש", "חלות", "לעשרון"]


def desert (ephahs : Nat) := 3*ephahs
def tenths (ephahs : Nat) := 10*ephahs
def thirdTenths (ephahs : Nat) := 3*tenths ephahs

theorem conversion (n : Nat) :
    ((words.drop 4).take 11 = ["חמש", "סאין", "ירושלמיות", "שהן", "שש", "מדבריות", "שתי", "איפות", "האיפה", "שלש", "סאין"]) ∧
    (5 * desert (2*n) = 6 * (5*n) ∧ tenths (2*n) = 20*n) := by
  refine ⟨by decide, ?_⟩
  unfold desert tenths
  omega

theorem thirds (x : Nat) :
    ((context77ap1.drop 13).take 6 = ["שלשה", "עשרונים", "ושליש", "לכל", "מין", "ומין"] ∧
     (context77ap1.drop 19).take 3 = ["ושלש", "חלות", "לעשרון"] ∧
     (words.drop 15).take 6 = ["עשרים", "עשרון", "עשרה", "לחמץ", "ועשרה", "למצה"]) ∧
    ((3*x + 3*10 = thirdTenths 2 ↔ x = 10) ∧ 3*10 = thirdTenths 1) := by
  refine ⟨by decide, ?_⟩
  unfold thirdTenths tenths
  omega

end Talmud.FiveJerusalemMeasures
