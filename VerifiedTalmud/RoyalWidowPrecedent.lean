import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 2:3:5-6. David and Saul appear in a precedent offered for a royal exception concerning a king’s widow.
MODEL: Test extension of the precedent by requiring both royal roles and widow status. No identification of individual spouses.
-/
namespace Talmud.RoyalWidowPrecedent
open Catalog

def test (v w : Person) (k m s : Prop) := v=«king-david» ∧ w=«king-saul» ∧ (k ∧ m ∧ s)

theorem criterion (k m : Prop) :
    test «king-david» «king-saul» k m True ∧ ¬test «king-david» «king-saul» k m False ↔ k ∧ m := by
  simp [test,«king-david»,«king-saul»] at * <;> grind

theorem boundary (k m s : Prop) (h : test «king-david» «king-saul» k m s) :
    ¬(k → test «king-david» «king-saul» k False s) ∧ ¬test «king-david» «king-saul» False m s := by
  simp [test,«king-david»,«king-saul»] at * <;> grind

end Talmud.RoyalWidowPrecedent
