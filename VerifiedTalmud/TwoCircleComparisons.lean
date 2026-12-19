import VerifiedTalmud.Catalog
/-! 8a:10. Use the stated approximation of three diameters for a circle inside a square. The difference from four sides is one quarter of the square’s perimeter. For a square inside a circle compare adding half its perimeter with the preceding diagonal estimate of seven fifths of a side times three. The proposal gives twenty-four for side four and strictly exceeds the estimate for every positive side. -/
namespace Talmud.TwoCircleComparisons
open Catalog

def words : List String := ["רבנן", "דקיסרי", "ואמרי", "לה", "דייני", "דקיסרי", "אמרי", "עיגולא", "דנפיק", "מגו", "ריבועא", "רבעא"]

def context8ap4 : List String := ["מכדי", "כל", "אמתא", "בריבועא", "אמתא", "ותרי", "חומשא", "באלכסונא", "בשיבסר", "נכי", "חומשי", "סגיא", "לא", "דק"]
def context8bp1 : List String := ["ריבועא", "דנפיק", "מגו", "עיגולא", "פלגא", "ולא", "היא", "דהא", "קחזינן", "דלא", "הוי", "כולי", "האי:"]
def around (side : Nat) := 4*side
def proposed (side : Nat) := around side + 2*side
def diagonalEstimateFifths (side : Nat) := 3*(7*side)

theorem textualCase (s : Nat) :
    ((words.drop 7).take 5 = ["עיגולא", "דנפיק", "מגו", "ריבועא", "רבעא"]) ∧
    (4 * (around s - 3*s) = around s) := by
  refine ⟨by decide, ?_⟩
  unfold around
  omega

theorem consequence (s : Nat) :
    ((words.drop 0).take 6 = ["רבנן", "דקיסרי", "ואמרי", "לה", "דייני", "דקיסרי"]) ∧
    (((context8ap4.drop 4).take 4 = ["אמתא", "ותרי", "חומשא", "באלכסונא"] ∧ (context8bp1.drop 0).take 5 = ["ריבועא", "דנפיק", "מגו", "עיגולא", "פלגא"] ∧ (context8bp1.drop 5).take 2 = ["ולא", "היא"]) ∧ (0 < s → proposed 4 = 24 ∧ diagonalEstimateFifths s < 5 * proposed s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold proposed diagonalEstimateFifths around
  omega

end Talmud.TwoCircleComparisons
