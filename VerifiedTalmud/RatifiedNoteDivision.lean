import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 7a:19-22. The parties acknowledge execution of the note but dispute repayment and the need for ratification.
MODEL: Use even face value d. Pay half under the division rule and zero where the note cannot support collection.
-/
namespace Talmud.RatifiedNoteDivision
open Catalog

def test (v : Person) (c : Prop) (d x : Nat) := (v=«rabi» ∧ ((c ∧ x+x=d) ∨ (¬c ∧ x=0))) ∨ (v=«rabban-shimon-b-gamliel-(ii)» ∧ x+x=d)

theorem criterion (c : Prop) (d x y : Nat) (h : test «rabi» c d x) (q : test «rabban-shimon-b-gamliel-(ii)» c d y) :
    (x=y ↔ c ∨ d=0) ∧ x≤y := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (d x y : Nat) (h : test «rabi» False d x) (q : test «rabban-shimon-b-gamliel-(ii)» False d y) :
    (y-x)+(y-x)=d ∧ test «rabi» True d y := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.RatifiedNoteDivision
