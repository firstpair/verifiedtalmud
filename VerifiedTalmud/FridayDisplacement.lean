import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:3:1-3. Rav’s single-author reply relies on the fourteenth being generally available, unlike the thirteenth in Ḥelbo’s account.
MODEL: Compare only the two proposed Friday advances from a Sabbath on the fourteenth or fifteenth.
-/
namespace Talmud.FridayDisplacement
open Catalog

def advance (v : Person) (sabbath : Nat) :=
  v=«rabbi-helbo» ∧ sabbath-1=14

theorem asymmetry (d : Nat) :
    advance «rabbi-helbo» d ↔ d=15 := by
  simp [advance]

theorem noUniformDecision :
    ¬∃ decision : Prop, ∀ d, d=14 ∨ d=15 → (advance «rabbi-helbo» d ↔ decision) := by
  rintro ⟨p,h⟩; have a := h 14 (by simp); have b := h 15 (by simp); simp [advance] at *

end Talmud.FridayDisplacement
