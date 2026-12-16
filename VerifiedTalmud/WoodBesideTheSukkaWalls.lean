import VerifiedTalmud.Catalog
/-! 30b:1–2. On Shmuel’s reading, the nearby wood lies beside the walls without forming part of the structure. Removing it does not dismantle the shelter. If both sets of wood contribute structurally, the same objection applies to both. Mere proximity cannot establish permission. -/
namespace Talmud.WoodBesideTheSukkaWalls
open Catalog

def paragraph1 : List String := ["מתני׳", "אין", "נוטלין", "עצים", "מן", "הסוכה", "אלא", "מן", "הסמוך", "לה:"]
def paragraph2 : List String := ["גמ׳", "מאי", "שנא", "מן", "הסוכה", "דלא", "דקא", "סתר", "אהלא", "מן", "הסמוך", "לה", "נמי", "קא", "סתר", "אהלא"]

def words : List String := paragraph1 ++ paragraph2
abbrev dismantle335 (structural removed : Bool) := structural && removed

theorem textualCase (r : Bool) :
    ((words.drop 1).take 9 = ["אין", "נוטלין", "עצים", "מן", "הסוכה", "אלא", "מן", "הסמוך", "לה:"]) ∧
    (dismantle335 false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    ((words.drop 13).take 13 = ["מן", "הסוכה", "דלא", "דקא", "סתר", "אהלא", "מן", "הסמוך", "לה", "נמי", "קא", "סתר", "אהלא"]) ∧
    (dismantle335 s true = dismantle335 true true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WoodBesideTheSukkaWalls
