import VerifiedTalmud.Catalog
/-! 104a:16. Scale is the number of small units in one seah. Hold all other requirements fixed. Use the kortov as the unit. A positive conversion factor suffices without fixing its value. -/
namespace Talmud.TheSingleKortovBelowForty
open Catalog

def words : List String := ["אמר", "ליה", "אין", "כל", "מדת", "חכמים", "כן", "היא", "בארבעים", "סאה", "טובל", "בארבעים", "סאה", "חסר", "קורטוב", "אינו", "יכול", "לטבול", "בהן"]

abbrev sufficient59 (volume scale : Nat) := 40*scale ≤ volume

theorem textualCase (u : Nat) :
    ((words.drop 3).take 8 = ["כל", "מדת", "חכמים", "כן", "היא", "בארבעים", "סאה", "טובל"]) ∧
    (sufficient59 (40*u) u) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient59
  omega

theorem consequence (u d : Nat) :
    ((words.drop 11).take 8 = ["בארבעים", "סאה", "חסר", "קורטוב", "אינו", "יכול", "לטבול", "בהן"]) ∧
    (0 < u → (sufficient59 (40*u-1+d) u ↔ 1 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient59
  omega

end Talmud.TheSingleKortovBelowForty
