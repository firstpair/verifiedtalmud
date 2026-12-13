import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 22b:2-4. A baraita counts three readers when delay costs labor. Ashi asks whether an added prayer should instead give the fast four.
MODEL: Compare the baraita with the proposed broad reading of an addition on nonfestival days only. Do not present the challenge as the conclusion.
-/
namespace Talmud.FastReaderCountChallenge
open Catalog

def test (v : Person) (challenge labor added : Prop) (count : Nat) := v=«rav-ashi» ∧ ((challenge ∧ added ∨ ¬challenge ∧ ¬labor) ∧ count=4 ∨ (challenge ∧ ¬added ∨ ¬challenge ∧ labor) ∧ count=3)

theorem criterion (l a : Prop) (x y : Nat) (_h : test «rav-ashi» False l a x) (_k : test «rav-ashi» True l a y) :
    x≠y ↔ (l ↔ a) := by
  simp [test] at * <;> grind

theorem boundary (l a : Prop) (x y : Nat) (_h : test «rav-ashi» False l a x) (_k : test «rav-ashi» True l a y) :
    x<y ↔ l ∧ a := by
  simp [test] at * <;> grind

end Talmud.FastReaderCountChallenge
