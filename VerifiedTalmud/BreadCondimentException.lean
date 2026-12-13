import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 40a:2. Rabbi Ḥiyya’s rule waits for every diner and the reported practice exempts bread needing no seasoning.
MODEL: For two diners count salt and relish separately at each place.
-/
namespace Talmud.BreadCondimentException
open Catalog

def test (v : Person) (n a s b r : Prop) := v=«rabbi-chiyya» ∧ (¬n ∨ ((a ∨ s) ∧ (b ∨ r)))

theorem criterion (a s b r : Prop) :
    test «rabbi-chiyya» False a s b r ∧ ¬test «rabbi-chiyya» True a s b r ↔ (¬a ∧ ¬s) ∨ (¬b ∧ ¬r) := by
  simp [test] at * <;> grind

theorem boundary (a s b r : Prop) :
    test «rabbi-chiyya» True a s b r ∧ ¬test «rabbi-chiyya» True a False b False ↔ (s ∧ ¬a ∧ (b ∨ r)) ∨ (r ∧ ¬b ∧ (a ∨ s)) := by
  simp [test] at * <;> grind

end Talmud.BreadCondimentException
