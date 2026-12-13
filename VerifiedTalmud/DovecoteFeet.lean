import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 23b:6-7. Yirmeya raises the case of feet straddling the fifty-cubit limit.
MODEL: Compare nearest and farthest foot tests in whole cubits. Include fifty on the near side. No answer to the legal dilemma is presumed.
-/
namespace Talmud.DovecoteFeet
open Catalog

def disputed (v : Person) (left right : Nat) :=
  v=«rabbi-yirmeyah» ∧ min left right≤50 ∧ 50<max left right

theorem translate (a b d : Nat) (h : a≤b) :
    disputed «rabbi-yirmeyah» (a+d) (b+d) ↔ 50<b+d ∧ a+d≤50 := by
  simp [disputed]; omega

theorem adjacent (a : Nat) :
    disputed «rabbi-yirmeyah» a (a+1) ↔ a=50 := by
  simp [disputed]; omega

end Talmud.DovecoteFeet
