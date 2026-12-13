import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 32b:6-8. Abaye rejects Zevid’s proposed analogy to the Levites because their saying is accompanied by answering.
MODEL: Every candidate contains the word for saying. Model only the additional matching restriction on answering, not the full method of verbal analogy.
-/
namespace Talmud.VerbalAnalogy
open Catalog

def corresponds (v : Person) (target source : Prop) :=
  v=«abaye» ∧ (target ↔ source)

theorem exclusive (x : Prop) :
    corresponds «abaye» x False ↔ ¬corresponds «abaye» x True := by
  simp [corresponds]

theorem transitive (a b c : Prop) (h : corresponds «abaye» a b) (k : corresponds «abaye» b c) :
    corresponds «abaye» a c ∧ ¬corresponds «abaye» a (¬c) := by
  unfold corresponds at *; grind

end Talmud.VerbalAnalogy
