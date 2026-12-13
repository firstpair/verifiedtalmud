import VerifiedTalmud.Catalog
/-! 15a:1–5. Distinguish a surface reading of Judah’s account from the Gemara’s reinterpretation. Booleans are actions actually performed. Removing alternate boards suffices regardless of whether loosening has also occurred. -/
namespace Talmud.RoofAlternatives
open Catalog

def initial (p : Person) (loosen remove : Prop) := p = «rabbi-yehudah-b-ilai» ∧ loosen ∧ remove
def revised (p : Person) (_loosen remove : Prop) :=
  (p = «rabbi-yehudah-b-ilai» ∨ p = «rabbi-meir») ∧ remove
def hillel (p : Person) (loosen remove : Prop) := p = «rabbi-yehudah-b-ilai» ∧ (loosen ∨ remove)
theorem recovered (l r : Prop) :
    (revised «rabbi-yehudah-b-ilai» l r ∧ ¬initial «rabbi-yehudah-b-ilai» l r) ↔ (r ∧ ¬l) := by
  simp [revised,initial]; grind
theorem houses (l r : Prop) :
    (hillel «rabbi-yehudah-b-ilai» l r ∧ ¬revised «rabbi-yehudah-b-ilai» l r) ↔ (l ∧ ¬r) := by
  simp [hillel,revised]; grind
theorem coincidence (l r : Prop) : revised «rabbi-yehudah-b-ilai» l r ↔ revised «rabbi-meir» l r := by simp [revised]

end Talmud.RoofAlternatives
