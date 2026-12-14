import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32a:8–9. The first flag marks rolling to a new section, the second working from the outside; rolling is done from the outside. Tightening is done from the inside, not the outside. -/
namespace Talmud.RollingFromOutsideTighteningFromInside
open Catalog

def paragraph8 : List String := ["ואמר", "ר'", "שפטיה", "א\"ר", "יוחנן", "הגולל", "ספר", "תורה", "גוללו", "מבחוץ", "ואין", "גוללו", "מבפנים"]
def paragraph9 : List String := ["וכשהוא", "מהדקו", "מהדקו", "מבפנים", "ואינו", "מהדקו", "מבחוץ"]

def words : List String := paragraph8 ++ paragraph9
abbrev correctWay (rolling fromOutside : Bool) := if rolling then fromOutside else !fromOutside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shefatya» then decide ((words.drop 2).take 1 = ["שפטיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shefatya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["גוללו", "מבחוץ", "ואין", "גוללו", "מבפנים"]) ∧
    (correctWay true true = true ∧ correctWay true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shefatya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["מהדקו", "מבפנים", "ואינו", "מהדקו", "מבחוץ"]) ∧
    (correctWay false false = true ∧ correctWay false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RollingFromOutsideTighteningFromInside
