import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StadaNames
open Catalog
set_option autoImplicit false

def husbandReading (speaker child husband : Person) (namedStada : Person → Prop) :=
  speaker = «rav-chisda» ∧ child = «ben-stada» ∧ namedStada husband

def otherMan : Person := «pandeira-ben-stada-account»

theorem challenge (n : Person → Prop) (different : ¬n «pappos-b-yehuda»)
    (h : Person) (r : husbandReading «rav-chisda» «ben-stada» h n) :
    (otherMan = «pandeira-ben-stada-account») ∧
    (h ≠ «pappos-b-yehuda») := by
  refine ⟨by decide, ?_⟩
  intro eq
  exact different (eq ▸ r.2.2)

def mother : Person := «miriam-mother-of-ben-stada»

theorem alternative (n : Person → Prop) (different : ¬n «pappos-b-yehuda»)
    (maternal nickname : Prop) :
    (mother = «miriam-mother-of-ben-stada») ∧
    ((husbandReading «rav-chisda» «ben-stada» «pappos-b-yehuda» n ∨ maternal ∨ nickname)
    ∧ ¬maternal ↔ nickname ∧ ¬maternal) := by
  refine ⟨by decide, ?_⟩
  unfold husbandReading
  grind

end Talmud.StadaNames
