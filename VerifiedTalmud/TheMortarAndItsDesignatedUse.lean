import VerifiedTalmud.Catalog
/-! 124a:5. The explanation assigns the mortar to Rabbi Neḥemya’s restriction. Interpret designated use as a necessary condition for permitted movement. The constraint allows leaving it in place in either case. It imposes no positive duty to move it. -/
namespace Talmud.TheMortarAndItsDesignatedUse
open Catalog

def words : List String := ["מדוכה", "ר'", "נחמיה", "היא:"]

abbrev restriction258 (designated moved : Bool) := moved = true → designated = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 1).take 2 = ["ר'", "נחמיה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 4 = ["מדוכה", "ר'", "נחמיה", "היא:"]) ∧
    (restriction258 d true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 4 = ["מדוכה", "ר'", "נחמיה", "היא:"]) ∧
    (restriction258 d false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheMortarAndItsDesignatedUse
