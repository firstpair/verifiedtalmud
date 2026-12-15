import VerifiedTalmud.Catalog
/-! 28a:6–7. The text treats the visible width as estimable. Equal widths are compatible with different lengths, illustrated here by two hypothetical garments. Model the gamma by the sum of the two sides. Shifting one unit between them preserves the sum while changing the ordered dimensions. -/
namespace Talmud.SeparateDimensionsAndTheGamma
open Catalog

def paragraph6 : List String := ["מדת", "ארכו", "ומדת", "רחבו", "תנתן", "למדת", "ארכו", "דמדת", "רחבו", "שעורי", "קא", "משער", "לה", "כד", "מכסי", "לה", "מרה", "וקאי", "ומדת", "ארכו", "לא", "משתער", "לה"]
def paragraph7 : List String := ["מדת", "ארכו", "ומדת", "רחבו", "ומדת", "גמיו", "ינתן", "למדת", "ארכו", "ורחבו"]

def words : List String := paragraph6 ++ paragraph7
abbrev gamma (length width : Nat) := length + width

theorem textualCase  :
    ((words.drop 4).take 3 = ["תנתן", "למדת", "ארכו"] ∧
     (words.drop 7).take 6 = ["דמדת", "רחבו", "שעורי", "קא", "משער", "לה"]) ∧
    (((5,3) : Nat × Nat).2 = (6,3).2 ∧ ((5,3) : Nat × Nat).1 ≠ (6,3).1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l w : Nat) :
    ((words.drop 27).take 6 = ["ומדת", "גמיו", "ינתן", "למדת", "ארכו", "ורחבו"]) ∧
    (gamma (l+1) w = gamma l (w+1) ∧ l+1 ≠ l) := by
  refine ⟨by decide, ?_⟩
  unfold gamma; omega

end Talmud.SeparateDimensionsAndTheGamma
