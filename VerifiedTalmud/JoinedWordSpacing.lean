import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 15b:27-28. Rava illustrates separating adjacent words with a repeated boundary sound.
MODEL: For two neighboring junctions model equality of consonants by matching labels. Each pause is required only if its own junction matches. Other reasons to pause are outside the model.
-/
namespace Talmud.JoinedWordSpacing
open Catalog

def test (v : Person) (a b : Prop) (x y z t : Nat) := v=«rava» ∧ ((x=y → a) ∧ (z=t → b))

theorem criterion (a b : Prop) (x y z t : Nat) (q : test «rava» a b x y z t) :
    ¬test «rava» b a x y z t ↔ x=y ∧ ¬b ∨ z=t ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (x y z t : Nat) :
    test «rava» True False x y z t ∨ test «rava» False True x y z t ↔ ¬(x=y ∧ z=t) := by
  simp [test] at * <;> grind

end Talmud.JoinedWordSpacing
