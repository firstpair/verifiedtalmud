import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 6b:3. Abaye requires opposite half-roof parapets with an excess.
MODEL: One-dimensional projection of equal aligned roof fronts. This computes overlap, not all lines of sight.
-/
namespace Talmud.RoofHalves
open Catalog

def rule (v : Person) (half a b : Nat) :=
  v=«abaye» ∧ half<a ∧ half<b ∧ a≤2*half ∧ b≤2*half

theorem overlap (h a b : Nat) (k : rule «abaye» h a b) :
    a+b-2*h = (a-h)+(b-h) ∧ 2≤a+b-2*h := by
  simp [rule] at k; omega

theorem rigid (h a b : Nat) (k : rule «abaye» h a b) :
    a+b-2*h=2 ↔ a=h+1 ∧ b=h+1 := by
  simp [rule] at k; omega

end Talmud.RoofHalves
