import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 18b:14. Shmuel describes Rabbi Yehuda’s rule for known colors. Rabbi Yoḥanan says all agree on known colors.
MODEL: Compare what the reports explicitly fix about Rabbi Yehuda and another ruling, without resolving the next page or an unknown color.
-/
namespace Talmud.KnownColors
open Catalog

def test (v : Person) (four judah other : Prop) := (judah ↔ four) ∧ (v=«shmuel-(amora)» ∨ (other ↔ four))

theorem extensionGap (f j o : Prop) :
    (test «shmuel-(amora)» f j o ∧ ¬test «rabbi-yochanan-b-napacha» f j o) ↔ (j ↔ f) ∧ ¬(j ↔ o) := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem projection (f j : Prop) :
    (∃ o : Prop, test «rabbi-yochanan-b-napacha» f j o) ↔ test «shmuel-(amora)» f j False := by
  constructor
  · rintro ⟨o,h⟩; simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at *; grind
  · intro h; exact ⟨f,by simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at *; grind⟩

end Talmud.KnownColors
