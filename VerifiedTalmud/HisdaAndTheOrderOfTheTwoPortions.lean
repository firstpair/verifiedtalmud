import VerifiedTalmud.Catalog
/-! 142a:6. Take larger ranks as higher positions in a stack. For distinct levels exactly one ordering obstructs access to the pure portion, and reversing the stack reverses the result. Assume the impure portion is above the pure one in a single stack. To raise the pure portion strictly above it, the increase must exceed their original separation. This quantifies the order comparison only. -/
namespace Talmud.HisdaAndTheOrderOfTheTwoPortions
open Catalog

def words : List String := ["מטלטלין", "תרומה", "וכו':", "אמר", "רב", "חסדא", "לא", "שנו", "אלא", "שטהורה", "למטה", "וטמאה", "למעלה", "אבל", "טהורה", "למעלה", "וטמאה", "למטה", "שקיל", "ליה", "לטהורה", "ושביק", "ליה", "לטמאה"]

def obstructs (pure impure : Nat) := pure < impure

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (p i : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 9).take 4 = ["שטהורה", "למטה", "וטמאה", "למעלה"] ∧
     (words.drop 14).take 4 = ["טהורה", "למעלה", "וטמאה", "למטה"]) ∧
    ((¬ (obstructs p i ↔ obstructs i p)) ↔ p ≠ i) := by
  refine ⟨by decide, ?_⟩
  unfold obstructs
  omega

theorem consequence (p i k : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 18).take 6 = ["שקיל", "ליה", "לטהורה", "ושביק", "ליה", "לטמאה"] ∧
     (words.drop 9).take 2 = ["שטהורה", "למטה"]) ∧
    (obstructs p i → (obstructs i (p+k) ↔ i-p < k)) := by
  refine ⟨by decide, ?_⟩
  unfold obstructs
  omega

end Talmud.HisdaAndTheOrderOfTheTwoPortions
