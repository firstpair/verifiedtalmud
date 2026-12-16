import VerifiedTalmud.Catalog
/-! 89b:3. Use a separate unit for each ingredient. The increment in flour is exactly the original flour quantity. The libations retain their ordinary amounts. For a positive quantity of either liquid, uniform doubling would overshoot at least one entry. -/
namespace Talmud.OnlyTheFlourIsDoubledForTheOmerLamb
open Catalog

def words : List String := ["הכבש", "הבא", "עם", "העומר", "אף", "על", "פי", "שמנחתו", "כפולה", "לא", "היו", "נסכיו", "כפולים:"]

abbrev omer126 (flour oil wine : Nat) := (2*flour,oil,wine)

theorem textualCase (f o w : Nat) :
    ((words.drop 0).take 9 = ["הכבש", "הבא", "עם", "העומר", "אף", "על", "פי", "שמנחתו", "כפולה"]) ∧
    ((omer126 f o w).1 - f = f) := by
  refine ⟨by decide, ?_⟩
  unfold omer126
  omega

theorem consequence (f o w : Nat) :
    ((words.drop 9).take 4 = ["לא", "היו", "נסכיו", "כפולים:"]) ∧
    (0 < o ∨ 0 < w → (omer126 f o w).2.1 < 2*o ∨ (omer126 f o w).2.2 < 2*w) := by
  refine ⟨by decide, ?_⟩
  simp; omega

end Talmud.OnlyTheFlourIsDoubledForTheOmerLamb
