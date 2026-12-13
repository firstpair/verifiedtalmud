import VerifiedTalmud.Catalog
/-! Sanhedrin 99b:7–8. SOURCE: three approaches followed by the
relationship with Eliphaz. MODEL: distinguish the people approached
from the father and child of the subsequent lineage in this account. -/
namespace Talmud.TimnaPetition
open Catalog

def approached (p q : Person) := p = «timna» ∧ q ∈ [«abraham»,«isaac»,«jacob»]
def lineage (mother father child : Person) :=
  mother = «timna» ∧ father = «elifaz1» ∧ child = «amalek»

theorem three : approached «timna» «abraham» ∧ approached «timna» «isaac» ∧ approached «timna» «jacob» := by
  unfold approached
  decide

theorem outside (p q : Person) (h : approached p q) : q ≠ «elifaz1» ∧ q ≠ «amalek» := by
  have a := h.2
  simp at a
  rcases a with rfl|rfl|rfl <;> decide

theorem roles (m f c q : Person) (h : lineage m f c) (k : approached m q) :
    q ≠ f ∧ q ≠ c := by
  rw [h.2.1,h.2.2]
  exact outside _ _ k

theorem later : lineage «timna» «elifaz1» «amalek» ∧ ¬approached «timna» «elifaz1» := by
  unfold lineage approached
  decide

end Talmud.TimnaPetition
