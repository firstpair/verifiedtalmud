import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 5a:15-16. Rabbi Yoḥanan asks whether two separate efforts of the same person count as a single act.
MODEL: Contrast a person-based rule with one also requiring continuity. Keep the question open.
-/
namespace Talmud.DividedAction
open Catalog

def test (v : Person) (strict samePerson separate : Prop) := v=«rabbi-yochanan-b-napacha» ∧ samePerson ∧ (strict → ¬separate)

theorem sensitive (p s : Prop) :
    (test «rabbi-yochanan-b-napacha» False p s ∧ ¬test «rabbi-yochanan-b-napacha» True p s) ↔ p ∧ s := by
  simp [test] at * <;> grind

theorem robust (p s : Prop) :
    (∀ q : Prop, test «rabbi-yochanan-b-napacha» q p s) ↔ p ∧ ¬s := by
  constructor
  · intro h; have k:=h True; simp [test] at k; exact k
  · intro h q; exact ⟨rfl,h.1,fun _ => h.2⟩

end Talmud.DividedAction
