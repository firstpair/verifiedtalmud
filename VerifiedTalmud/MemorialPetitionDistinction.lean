import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 93b:16. The reply distinguishes Nehemiah’s self-credit from David’s prayer for mercy.
MODEL: Both ask to be remembered. Test the proposed inference to self-credit with a mercy-only exception. No rule about other biblical books is assumed.
-/
namespace Talmud.MemorialPetitionDistinction
open Catalog

def test (v : Person) (r m : Prop) := r ∧ (v=«nehemiah» ∧ ¬m ∨ v=«king-david» ∧ m)

theorem criterion (r m : Prop) :
    (test «nehemiah» r m ∨ test «king-david» r m) ∧ ¬(test «nehemiah» r m ∧ test «king-david» r m) ↔ r := by
  simp [test,«nehemiah»,«king-david»] at * <;> grind

theorem boundary (r m n : Prop) :
    test «nehemiah» r m ∧ test «king-david» r n ↔ r ∧ ¬m ∧ n := by
  simp [test,«nehemiah»,«king-david»] at * <;> grind

end Talmud.MemorialPetitionDistinction
