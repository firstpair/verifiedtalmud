import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 32a:3. Rav avoids a ferry carrying someone of another nation and Samuel seeks that condition.
MODEL: Compare their reported choices across a collection of ferries. Treat the accounts as personal practices.
-/
namespace Talmud.FerryChoiceContrast
open Catalog

def test (v : Person) (mixed : Nat → Prop) (boat : Nat) := v=«rav» ∧ ¬mixed boat ∨ v=«shmuel-(amora)» ∧ mixed boat

theorem criterion (m : Nat → Prop) (i : Nat) :
    test «rav» m i ↔ ¬test «shmuel-(amora)» m i := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (m : Nat → Prop) (i j : Nat) (_h : test «rav» m i) (_k : test «shmuel-(amora)» m j) :
    i≠j ∧ ¬test «rav» m j ∧ ¬test «shmuel-(amora)» m i := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.FerryChoiceContrast
