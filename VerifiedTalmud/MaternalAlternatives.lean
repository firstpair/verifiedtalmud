import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 43a:2-3. The Gemara connects Pinehas to Joseph and Jethro through opposite maternal branches while preserving both orders.
MODEL: Arguments denote ancestral families rather than immediate grandparents. The derivation is conditional on these alternatives.
-/
namespace Talmud.MaternalAlternatives
open Catalog

def test (v : Person) (left right : Person) := v=«pinchas» ∧ ((left=«joseph» ∧ right=«yitro») ∨ (left=«yitro» ∧ right=«joseph»))

theorem uniqueOther (a b c : Person) (h : test «pinchas» a b) (k : test «pinchas» a c) :
    b=c ∧ a≠b := by
  simp [test,«pinchas»,«joseph»,«yitro»] at * <;> grind

theorem reversal (a b : Person) (h : test «pinchas» a b) :
    test «pinchas» b a ∧ ((a=«joseph») ↔ (b=«yitro»)) := by
  simp [test,«pinchas»,«joseph»,«yitro»] at * <;> grind

end Talmud.MaternalAlternatives
