import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 167a:4. Abaye advises keeping numbers three through ten off a line ending and repeating the wording if needed.
MODEL: Abstract positions as distances from line end. Test whether a repeated amount has at least one internal appearance without assuming repetition always changes position.
-/
namespace Talmud.NumberPlacement
open Catalog

def adequate (v : Person) (n gap : Nat) :=
  v=«abaye» ∧ (3≤n ∧ n≤10 → gap>0)

theorem copies (n a b : Nat) :
    ¬(adequate «abaye» n a ∨ adequate «abaye» n b) ↔ 3≤n ∧ n≤10 ∧ a+b=0 := by
  simp [adequate]; omega

theorem spacing (n a b : Nat) (k : a≠b) :
    adequate «abaye» n a ∨ adequate «abaye» n b := by
  simp [adequate]; omega

end Talmud.NumberPlacement
