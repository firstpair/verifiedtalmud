import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 3b:11. The response aligns Rabbi Hiyya with Rabbi Meir and extends reasoning about the offering to the added fifth.
MODEL: Track the shared inference pattern from an admission to witnesses for each charge. Use o and f for admission liability, and a and b for corresponding witness liability. The transfer is an interpretive premise, not an independent proof of the analogy.
-/
namespace Talmud.WitnessFifthInference
open Catalog

def test (v w : Person) (o f a b : Prop) := v=«rabbi-chiyya» ∧ w=«rabbi-meir» ∧ ((o → a) ∧ (f → b))

theorem criterion (o f a b : Prop) (h : test «rabbi-chiyya» «rabbi-meir» o f a b) (q : o ∧ f) :
    a ∧ b ∧ ¬test «rabbi-chiyya» «rabbi-meir» o f a False := by
  simp [test,«rabbi-chiyya»,«rabbi-meir»] at * <;> grind

theorem boundary (o f a : Prop) (q : o) :
    test «rabbi-chiyya» «rabbi-meir» o f a False ↔ a ∧ ¬f := by
  simp [test,«rabbi-chiyya»,«rabbi-meir»] at * <;> grind

end Talmud.WitnessFifthInference
