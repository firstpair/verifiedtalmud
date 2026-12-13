import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 80b:13. Rav limits the group rule by character and Yosef invokes a coordinated group of ten as a counterexample to restraint from numbers alone.
MODEL: Compare a count-only sufficiency claim with the qualified rule in the two and ten examples. No real-world safety or conduct prediction.
-/
namespace Talmud.GroupSizeAlone
open Catalog

def test (v : Person) (interlocutor : Person) (qualified trustworthy : Prop) (count : Nat) := v=«rav» ∧ interlocutor=«rav-yosef-b-chiyya» ∧ (count=2 ∨ count=10) ∧ (qualified → trustworthy)

theorem criterion (t : Prop) (n : Nat) :
    test «rav» «rav-yosef-b-chiyya» False t n ∧ ¬test «rav» «rav-yosef-b-chiyya» True t n ↔ ¬t ∧ (n=2 ∨ n=10) := by
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (t : Prop) :
    test «rav» «rav-yosef-b-chiyya» True t 2 ↔ test «rav» «rav-yosef-b-chiyya» True t 10 := by
  simp [test,«rav»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.GroupSizeAlone
