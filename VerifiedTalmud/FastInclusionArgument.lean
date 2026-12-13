import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 6b:18. Abaye offers the image of a bundle for the inclusion condition after the galbanum argument.
MODEL: Test only whether a communal fast lacks the specified participants. Presence removes this objection without establishing a valid fast.
-/
namespace Talmud.FastInclusionArgument
open Catalog

def test (v : Person) (members included : Nat) := v=«abaye» ∧ 0<included ∧ included≤members

theorem criterion (a b x y : Nat) (_p : x≤a) (_q : y≤b) :
    test «abaye» (a+b) (x+y) ↔ test «abaye» a x ∨ test «abaye» b y := by
  simp [test] at * <;> grind

theorem boundary (a x k : Nat) (_h : test «abaye» a x) (_p : k≤x) :
    ¬test «abaye» (a-k) (x-k) ↔ k=x := by
  simp [test] at * <;> grind

end Talmud.FastInclusionArgument
