import VerifiedTalmud.Catalog
/-! 97b:8–9. The altar is ten cubits of six handbreadths, so sixty, and its half is thirty. From the horns down to the surrounding ledge is twenty-four handbreadths, six short of the thirty that mark half the altar. -/
namespace Talmud.BirdBloodBelowTheHalfwayLine
open Catalog

def paragraph8 : List String := ["אלא", "חיק", "האמה", "כניסה", "אמה", "רוחב", "כניסה", "גבולה", "אל", "שפתה", "סביב", "כניסה"]
def paragraph9 : List String := ["מזבח", "כמה", "הוה", "ליה", "שיתין", "פלגיה", "דמזבח", "כמה", "הוי", "תלתין", "מקרנות", "ועד", "סובב", "כמה", "הוי", "עשרים", "וארבעה", "כמה", "בציר", "לפלגיה", "דמזבח", "ששה", "ותנן", "אם", "עשאה", "למטה", "מרגליו", "אפילו", "אמה", "אחת", "כשרה"]

def words : List String := paragraph8 ++ paragraph9
abbrev handbreadthsPerCubit : Nat := 6
abbrev altarHeight (cubits : Nat) : Nat := cubits * handbreadthsPerCubit
abbrev belowHalf (hornsToLedge : Nat) : Nat := altarHeight 10 / 2 - hornsToLedge

theorem textualCase  :
    ((words.drop 12).take 5 = ["מזבח", "כמה", "הוה", "ליה", "שיתין"]) ∧
    (altarHeight 10 = 60 ∧ altarHeight 10 / 2 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 5 = ["כמה", "בציר", "לפלגיה", "דמזבח", "ששה"]) ∧
    (belowHalf 24 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdBloodBelowTheHalfwayLine
