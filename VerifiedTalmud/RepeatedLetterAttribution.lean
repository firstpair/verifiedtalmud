import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 103b:5. Yehuda transmits Rabban Gamliel’s repeated-letter examples. The Gemara distinguishes his own and his teacher’s positions.
MODEL: Compare the permissive criterion of two occurrences in a meaningful word with the requirement for distinct letters. Do not generalize to meaningless repetitions.
-/
namespace Talmud.RepeatedLetterAttribution
open Catalog

def test (v : Person) (teacher : Person) (reported meaningful : Prop) (first second : Nat) := v=«rabbi-yehudah-b-ilai» ∧ teacher=«rabban-gamliel» ∧ meaningful ∧ (reported ∨ first≠second)

theorem criterion (m : Prop) (a b : Nat) :
    test «rabbi-yehudah-b-ilai» «rabban-gamliel» True m a b ∧ ¬test «rabbi-yehudah-b-ilai» «rabban-gamliel» False m a b ↔ m ∧ a=b := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabban-gamliel»] at * <;> grind

theorem boundary (a b : Nat) :
    (∀ m : Prop, test «rabbi-yehudah-b-ilai» «rabban-gamliel» True m a b ↔ test «rabbi-yehudah-b-ilai» «rabban-gamliel» False m a b) ↔ a≠b := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h m
    simp [test,h]

end Talmud.RepeatedLetterAttribution
