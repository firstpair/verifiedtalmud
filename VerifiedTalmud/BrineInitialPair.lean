import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 108b:4. Rabbi Yose rejects the quantity distinction and specifies how the first pair of ingredients matters.
MODEL: Take a sequence of three ingredients with distinct integral ranks for oil o, salt s and water t. The initial pair must contain oil. No cooking instruction is inferred.
-/
namespace Talmud.BrineInitialPair
open Catalog

def test (v : Person) (o s t : Nat) := v=«rabbi-yose-b-chalafta» ∧ (o≠s ∧ s≠t ∧ o≠t ∧ (o<s ∨ o<t))

theorem criterion (o s t : Nat) (q : test «rabbi-yose-b-chalafta» o s t) :
    test «rabbi-yose-b-chalafta» o t s ∧ o<max s t := by
  simp [test] at * <;> grind

theorem boundary (o s t : Nat) (q : o<s) (h : s<t) :
    test «rabbi-yose-b-chalafta» o s t ∧ test «rabbi-yose-b-chalafta» s o t ∧ ¬test «rabbi-yose-b-chalafta» t o s := by
  simp [test] at * <;> grind

end Talmud.BrineInitialPair
