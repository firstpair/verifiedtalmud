import VerifiedTalmud.Catalog
/-! 53b:22–23. Joshua ben Hananiah and the boy. Distinguish length to the outskirts from total length to entry. Costs are abstract nonnegative lengths, not distances reported in the text. -/
namespace Talmud.ShortAndLong
open Catalog

def advice : List String := ["זו", "קצרה", "וארוכה", "וזו", "ארוכה", "וקצרה"]

def first (p : Person) (short long : Nat) := p = «rabbi-yehoshua-b-hananyah» ∧ short < long
def reversal (s l x y : Nat) := l+y < s+x
theorem threshold (s l x y : Nat) (h : first «rabbi-yehoshua-b-hananyah» s l) :
    reversal s l x y ↔ l-s+y < x := by
  have := h.2; unfold reversal; omega
theorem necessary (s l x y : Nat) (h : first «rabbi-yehoshua-b-hananyah» s l) (r : reversal s l x y) :
    y < x := by have := (threshold s l x y h).mp r; omega
theorem sharp (s l y : Nat) (h : first «rabbi-yehoshua-b-hananyah» s l) :
    ¬reversal s l (l-s+y) y ∧ reversal s l (l-s+y+1) y := by
  rw [threshold _ _ _ _ h,threshold _ _ _ _ h]; omega
theorem detour (s l y : Nat) (_h : first «rabbi-yehoshua-b-hananyah» s l) (positive : 0 < s) :
    l+y < s+s+l+y := by omega

end Talmud.ShortAndLong
