import VerifiedTalmud.Catalog
/-! 32a:12–15. Slowness is not a pause; with no pause the slaughter is valid however long it takes, here against slaughter times of 1 and 100. Two pauses each shorter than a slaughter may together reach it; the model takes pauses of 2 and 2 against a slaughter time of 3. Rav Huna son of Rav Natan’s further dilemma remains unresolved. -/
namespace Talmud.PausesDuringSlaughterAndTheBluntKnife
open Catalog

def paragraph12 : List String := ["אמר", "רבא", "השוחט", "בסכין", "רעה", "אפילו", "כל", "היום", "כולו", "כשרה"]
def paragraph13 : List String := ["בעי", "רבא", "שהיות", "מהו", "שיצטרפו"]
def paragraph14 : List String := ["ותפשוט", "לה", "מדידיה", "התם", "בדלא", "שהה"]
def paragraph15 : List String := ["בעי", "רב", "הונא", "בריה", "דרב", "נתן", "שהה", "במיעוט", "סימנים", "מהו", "תיקו:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev invalidByPause (pause slaughterTime : Nat) : Bool := decide (pause ≥ slaughterTime)
abbrev invalidIfCombined (pause1 pause2 slaughterTime : Nat) : Bool := decide (pause1 + pause2 ≥ slaughterTime)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 23).take 4 = ["הונא", "בריה", "דרב", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 2).take 8 = ["השוחט", "בסכין", "רעה", "אפילו", "כל", "היום", "כולו", "כשרה"]) ∧
    (invalidByPause 0 1 = false ∧ invalidByPause 0 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 12).take 3 = ["שהיות", "מהו", "שיצטרפו"]) ∧
    (invalidByPause 2 3 = false ∧ invalidIfCombined 2 2 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PausesDuringSlaughterAndTheBluntKnife
