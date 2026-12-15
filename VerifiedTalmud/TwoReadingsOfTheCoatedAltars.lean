import VerifiedTalmud.Catalog
/-! 27a:4–6. The emendation makes coating decisive. The alternative reply to Rabbi Eliezer makes it subordinate to the fixed wooden structure. Hold the fixed wooden base constant and isolate only the contribution of coating. -/
namespace Talmud.TwoReadingsOfTheCoatedAltars
open Catalog

def paragraph4 : List String := ["וחכמים", "אומרים", "מפני", "שהן", "מצופין:", "אדרבה", "כיון", "דמצופין", "נינהו", "מיטמאו", "אימא", "וחכמים", "מטמאין", "מפני", "שהן", "מצופין"]
def paragraph5 : List String := ["ואב\"א", "רבנן", "לר\"א", "קאמרי", "מאי", "דעתיך", "משום", "דמצופין"]
def paragraph6 : List String := ["מיבטל", "בטיל", "צפויין", "גבייהו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev affectedByCoating (coated subordinate : Bool) := coated && !subordinate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 1 = ["לר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 6 = ["אימא", "וחכמים", "מטמאין", "מפני", "שהן", "מצופין"] ∧
     (words.drop 16).take 4 = ["ואב\"א", "רבנן", "לר\"א", "קאמרי"] ∧
     (words.drop 24).take 4 = ["מיבטל", "בטיל", "צפויין", "גבייהו"]) ∧
    (affectedByCoating true false = true ∧ affectedByCoating true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 2 = ["משום", "דמצופין"] ∧
     (words.drop 24).take 4 = ["מיבטל", "בטיל", "צפויין", "גבייהו"]) ∧
    (affectedByCoating c false ≠ affectedByCoating c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoReadingsOfTheCoatedAltars
