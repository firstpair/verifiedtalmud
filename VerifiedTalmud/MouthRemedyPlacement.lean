import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 84b:2. Rav Ashi argues from the position of the dissent that it does not extend to the second teaching.
MODEL: Model the editorial premise as conditional on standard grouping. A joint objection would follow both clauses. No medical claim is implied.
-/
namespace Talmud.MouthRemedyPlacement
open Catalog

def test (v : Person) (g d : Prop) (x y p : Nat) := v=«rav-ashi» ∧ (x<y ∧ x≤p ∧ (g ∧ d → y≤p))

theorem criterion (g d : Prop) (x y p : Nat) (h : test «rav-ashi» g d x y p) (q : p<y) (t : d) :
    ¬g ∧ ¬test «rav-ashi» True d x y p := by
  simp [test] at * <;> grind

theorem boundary (x y p : Nat) (h : x≤p) (q : p<y) :
    test «rav-ashi» True True x y (p+(y-p)) ∧ ¬test «rav-ashi» True True x y p := by
  simp [test] at * <;> grind

end Talmud.MouthRemedyPlacement
