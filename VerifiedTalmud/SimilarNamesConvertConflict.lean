import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 16a:15-16. Rav Ashi distinguishes Kartuyim from Karduyim to reconcile the report of Rami bar Yehezkel with acceptance of the latter.
MODEL: Represent a common decision as a predicate on groups with arbitrary identifiers. Use the corrected negative report in both versions, with no claim about modern populations.
-/
namespace Talmud.SimilarNamesConvertConflict
open Catalog

def test (v w : Person) (a b : Nat) (p : Nat → Prop) := v=«rav-ashi» ∧ w=«rami-b-yechezkel» ∧ p a ∧ ¬p b

theorem criterion (a b : Nat) :
    (∃ p : Nat → Prop, test «rav-ashi» «rami-b-yechezkel» a b p) ↔ a≠b := by
  constructor
  · rintro ⟨p,_,_,h,q⟩ rfl
    exact q h
  · exact fun h => ⟨fun x => a=x,rfl,rfl,rfl,h⟩

theorem boundary (a b : Nat) (p q : Nat → Prop) (h : test «rav-ashi» «rami-b-yechezkel» a b p) (k : test «rav-ashi» «rami-b-yechezkel» a b q) :
    ∀ x, ¬(p x ↔ q x) → x≠a ∧ x≠b := by
  simp [test,«rav-ashi»,«rami-b-yechezkel»] at * <;> grind

end Talmud.SimilarNamesConvertConflict
