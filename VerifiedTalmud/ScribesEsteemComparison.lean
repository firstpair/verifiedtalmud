import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:4:2. Two reports in Rabbi Yohanan’s name compare esteem while Rabbi Yehuda ben Pazi adduces the Rabbi Tarfon contrast.
MODEL: Use ordinal ranks only. The strict inference requires taking the greater stated consequence as evidence of greater esteem, a premise of the argument.
-/
namespace Talmud.ScribesEsteemComparison
open Catalog

def test (v : Person) (u : Prop) (s t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (s=t ∨ t<s) ∨ v=«rabbi-yehudah-b-pazi» ∧ (u → t<s)

theorem criterion (s t : Nat) :
    test «rabbi-yochanan-b-napacha» True s t ∧ ¬test «rabbi-yehudah-b-pazi» True s t ↔ s=t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-pazi»] at * <;> grind

theorem boundary (s t : Nat) (q : test «rabbi-yochanan-b-napacha» False s t) :
    (test «rabbi-yehudah-b-pazi» False s t ∧ ¬test «rabbi-yehudah-b-pazi» True s t) ↔ s=t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-pazi»] at * <;> grind

end Talmud.ScribesEsteemComparison
