import VerifiedTalmud.Catalog
/-! 70b:5. Dortai’s attributed position, reconstructed using Rav’s explanation in the next paragraph. No attribution of a contrary ruling from silence. -/
namespace Talmud.FestivalInference
open Catalog

def reasoning (p : Person) (paschal included festival : Prop) :=
  p = «yehudah-b-dortai» ∧ (paschal ∧ included → festival)

theorem consequence (i f : Prop) (h : reasoning «yehudah-b-dortai» True i f) : i → f :=
  fun hinc => h.2 ⟨trivial,hinc⟩

theorem missingPremise (p i : Prop) : reasoning «yehudah-b-dortai» p i False ↔ ¬ p ∨ ¬ i := by
  simp [reasoning]
  grind

end Talmud.FestivalInference
