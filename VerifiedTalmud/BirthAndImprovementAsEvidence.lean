import VerifiedTalmud.Catalog
/-! 57b:15. Aḥa bar Yaakov lists birth as compatible with the classification. Possibility alone defeats the proposed exclusion. Improvement too is compatible. The paragraph only begins Ameimar’s separate statement about eggs, so no ruling about eggs is inferred here. -/
namespace Talmud.BirthAndImprovementAsEvidence
open Catalog

def words : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "הלכה", "טרפה", "יולדת", "ומשבחת", "אמר", "אמימר", "הני", "ביעי", "דטרפה"]

inductive Observation where | birth | improved deriving DecidableEq
abbrev compatible := [Observation.birth,.improved]

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  if p = «amemar» then decide ((words.drop 10).take 1 = ["אמימר"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "אחא", "בר", "יעקב", "הלכה", "טרפה", "יולדת"]) ∧
    (Observation.birth ∈ compatible) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 6).take 3 = ["טרפה", "יולדת", "ומשבחת"]) ∧
    (Observation.improved ∈ compatible ∧ Observation.improved ≠ Observation.birth) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirthAndImprovementAsEvidence
