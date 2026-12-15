import VerifiedTalmud.Catalog
/-! 53b:8–10. Number the stain day one and the next day two as in the aligned explanation. Track only entry past the seven days. Ravina’s earlier proposed reversal is left unnumbered. This compares the first boundary only. No later cycle classification is inferred. -/
namespace Talmud.NahmanAndTheShiftOfTheSevenDays
open Catalog

def paragraph8 : List String := ["מתקנה", "עוותי", "מעוית", "לה", "אמר", "רבינא", "איפוך"]
def paragraph9 : List String := ["רב", "נחמן", "אמר", "לעולם", "לא", "תיפוך", "שהוא", "מתקן", "הלכותיה", "לידי", "זיבה"]
def paragraph10 : List String := ["ואני", "מעוות", "הלכותיה", "לידי", "זיבה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev laterPhase (start day : Nat) := start + 7 ≤ day

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 11 = ["רב", "נחמן", "אמר", "לעולם", "לא", "תיפוך", "שהוא", "מתקן", "הלכותיה", "לידי", "זיבה"]) ∧
    (laterPhase 1 8 ∧ ¬ laterPhase 2 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 5 = ["ואני", "מעוות", "הלכותיה", "לידי", "זיבה"]) ∧
    ((laterPhase 1 d ∧ ¬ laterPhase 2 d) ↔ d = 8) := by
  refine ⟨by decide, ?_⟩
  unfold laterPhase; omega

end Talmud.NahmanAndTheShiftOfTheSevenDays
