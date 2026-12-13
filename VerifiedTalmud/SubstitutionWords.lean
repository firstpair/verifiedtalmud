import VerifiedTalmud.Catalog
/-! 2b:2–3. Two arguments for including a woman. Treat the doubled verb and the introductory word as separately available textual grounds. Preserve the shared conclusion. -/
namespace Talmud.SubstitutionWords
open Catalog

def derives (p : Person) (verb particle : Prop) :=
  if p = «rabbi-yehudah-b-ilai» then verb else particle
def both (verb particle : Prop) := derives «rabbi-yehudah-b-ilai» verb particle ∧ particle
theorem support (v w : Prop) : (derives «rabbi-yehudah-b-ilai» v w ↔ w) ↔ (v ↔ w) := by simp [derives]
theorem necessary (v w : Prop) : both v w ↔ v ∧ w := by simp [both, derives]
theorem separate : derives «rabbi-yehudah-b-ilai» True False ∧ ¬derives «rabbi-yehudah-b-ilai» False True := by simp [derives]

end Talmud.SubstitutionWords
