import VerifiedTalmud.Catalog
/-! 36b:4. Include the Levites below with the Gerizim group. If the slope count is at most the Ebal count, the added group must exceed the difference. For a nonnegative shortfall the exact deficit gives equality. Strict superiority requires at least one more. -/
namespace Talmud.CountingLeviBelowTheMountains
open Catalog

def words : List String := ["ואלא", "מאי", "והחציו", "תנא", "חציו", "של", "מול", "הר", "גריזים", "מרובה", "מחציו", "של", "הר", "עיבל", "מפני", "שלוי", "למטה"]

abbrev gerizim158 (slope below : Nat) := slope + below

theorem textualCase (g e l : Nat) :
    ((words.drop 4).take 10 = ["חציו", "של", "מול", "הר", "גריזים", "מרובה", "מחציו", "של", "הר", "עיבל"] ∧
     (words.drop 14).take 3 = ["מפני", "שלוי", "למטה"]) ∧
    (g ≤ e → (e < gerizim158 g l ↔ e-g < l)) := by
  refine ⟨by decide, ?_⟩
  unfold gerizim158
  omega

theorem consequence (g e : Nat) :
    ((words.drop 9).take 8 = ["מרובה", "מחציו", "של", "הר", "עיבל", "מפני", "שלוי", "למטה"]) ∧
    (g ≤ e → gerizim158 g (e-g) = e ∧ gerizim158 g (e-g+1) = e+1) := by
  refine ⟨by decide, ?_⟩
  unfold gerizim158
  omega

end Talmud.CountingLeviBelowTheMountains
