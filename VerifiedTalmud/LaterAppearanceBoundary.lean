import VerifiedTalmud.Catalog
/-! 8a:10. Represent only the strict temporal condition in the teaching. The two catalog generations with this name are left unresolved. The strict ordering excludes simultaneity. The rest of the case is held fixed. -/
namespace Talmud.LaterAppearanceBoundary
open Catalog

def words : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "וכו':", "ת\"ר", "(דברים", "יט,", "ה)", "ומצא", "פרט", "לממציא", "את", "עצמו", "מכאן", "אמר", "רבי", "אליעזר", "בן", "יעקב", "אם", "משיצתה", "האבן", "מידו", "הוציא", "הלה", "את", "ראשו", "וקבלה", "פטור"]

def later (start appearance : Nat) := start < appearance

theorem textualCase (t a k : Nat) :
    ((words.drop 10).take 5 = ["ומצא", "פרט", "לממציא", "את", "עצמו"] ∧
     (words.drop 0).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) ∧
    (later (t+k) (a+k) ↔ later t a) := by
  refine ⟨by decide, ?_⟩
  unfold later
  omega

theorem consequence (a t : Nat) :
    ((words.drop 22).take 3 = ["משיצתה", "האבן", "מידו"] ∧
     (words.drop 25).take 6 = ["הוציא", "הלה", "את", "ראשו", "וקבלה", "פטור"]) ∧
    ((¬ later t a ∧ later t (a+1)) ↔ a = t) := by
  refine ⟨by decide, ?_⟩
  unfold later
  omega

end Talmud.LaterAppearanceBoundary
