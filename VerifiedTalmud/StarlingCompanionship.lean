import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 92b:12-13. Rabbi Eliezer’s starling and raven illustrate companionship from sameness of kind in the discussion of the palm proverb.
MODEL: Apply the proposed inference locally to pairs with an observed association. Test its transitive implications for kind alone, without inferring transitivity of friendship.
-/
namespace Talmud.StarlingCompanionship
open Catalog

def test (v : Person) (linked : Prop) (first second : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (linked → first=second)

theorem criterion (a b c : Nat) (_h : test «rabbi-eliezer-b-hyrcanus» True a b) (_k : test «rabbi-eliezer-b-hyrcanus» True b c) :
    test «rabbi-eliezer-b-hyrcanus» True a c ∧ test «rabbi-eliezer-b-hyrcanus» True c a := by
  simp [test] at * <;> grind

theorem boundary (a b c : Nat) (p q : Prop) (_h : test «rabbi-eliezer-b-hyrcanus» p a b) (_k : test «rabbi-eliezer-b-hyrcanus» q b c) (_d : a≠c) :
    (p→¬q) ∧ (q→¬p) := by
  simp [test] at * <;> grind

end Talmud.StarlingCompanionship
