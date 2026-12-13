import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 28b:4. Yoshiya of Usha's offer interpreted contrastively.
MODEL: Compare the Gemara's reading (some change, others do not) with a bare offer to exhibit a case.
-/
namespace Talmud.ChangingCorneas
open Catalog

def report (v : Person) (contrast : Bool) (changes : Nat → Prop) :=
  v = «rabbi-yoshiah-from-usha» ∧ (∃ i, changes i) ∧ (contrast = true → ∃ j, ¬changes j)

theorem distinct (c : Nat → Prop) (h : report «rabbi-yoshiah-from-usha» true c) :
    ∃ i j, i ≠ j ∧ c i ∧ ¬ c j := by
  obtain ⟨i,hi⟩ := h.2.1
  obtain ⟨j,hj⟩ := h.2.2 rfl
  exact ⟨i,j,fun e => hj (e ▸ hi),hi,hj⟩

theorem weakReading :
    ∃ c, report «rabbi-yoshiah-from-usha» false c ∧ ∀ i, c i := by
  exact ⟨fun _ => True, ⟨rfl, ⟨0,trivial⟩, by simp⟩, fun _ => trivial⟩

end Talmud.ChangingCorneas
