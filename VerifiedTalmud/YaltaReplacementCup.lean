import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 51b:5-7. Ulla’s replacement message to Yalta appeals to the blessing of the whole supply.
MODEL: Model Yalta’s receipt from the original cup or a different cup drawn from the same supply. Compare a strict cup-specific test with Ulla’s message without assuming Yalta accepts it.
-/
namespace Talmud.YaltaReplacementCup
open Catalog

def test (v w : Person) (r o c : Prop) := v=«ulla» ∧ w=«yalta» ∧ (o ∨ r ∧ c)

theorem criterion (o c : Prop) :
    test «ulla» «yalta» True o c ∧ ¬test «ulla» «yalta» False o c ↔ c ∧ ¬o := by
  simp [test,«ulla»,«yalta»] at * <;> grind

theorem boundary (r o c : Prop) (q : test «ulla» «yalta» r o c) :
    test «ulla» «yalta» r c o ↔ r ∨ c := by
  simp [test,«ulla»,«yalta»] at * <;> grind

end Talmud.YaltaReplacementCup
