import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 31b:9. Rav Huna allows stopping within the Deuteronomy curses, restricting the no-break rule to Leviticus.
MODEL: Represent one continuous assigned reading by first and last positions. Test only intermediate breaks in these books.
-/
namespace Talmud.CursesReadingBreak
open Catalog

def test (v : Person) (leviticus : Prop) (first stop last : Nat) := v=«rav-huna» ∧ first≤stop ∧ stop≤last ∧ (leviticus → stop=first ∨ stop=last)

theorem criterion (f s l : Nat) :
    test «rav-huna» False f s l ∧ ¬test «rav-huna» True f s l ↔ f<s ∧ s<l := by
  simp [test] at * <;> grind

theorem boundary (f l : Nat) :
    (∃ s, test «rav-huna» False f s l ∧ ¬test «rav-huna» True f s l) ↔ f+2≤l := by
  constructor
  · rintro ⟨s,k⟩
    have q := (criterion f s l).mp k
    omega
  · intro h
    exact ⟨f+1,(criterion _ _ _).mpr (by omega)⟩

end Talmud.CursesReadingBreak
