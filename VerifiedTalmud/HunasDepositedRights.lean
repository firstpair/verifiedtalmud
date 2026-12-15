import VerifiedTalmud.Catalog
/-! 27b:4–5. Compare face value with the remaining debt in the counterexample to the custody distinction. No ruling on enforceability is assumed. Count completed days and allow payment through day thirty. Model the stated condition alone. -/
namespace Talmud.HunasDepositedRights
open Catalog

def paragraph4 : List String := ["ולרב", "הונא", "מכדי", "אסמכתא", "היא", "ואסמכתא", "לא", "קניא", "שאני", "הכא", "דמיתפסן", "זכותן"]
def paragraph5 : List String := ["והיכא", "דמיתפסין", "לאו", "אסמכתא", "היא", "והתנן", "מי", "שפרע", "מקצת", "חובו", "והשליש", "את", "שטרו", "ואמר", "אם", "אין", "אני", "נותן", "לו", "מכאן", "עד", "ל'", "יום", "תן", "לו", "שטרו"]

def words : List String := paragraph4 ++ paragraph5
abbrev exposed (face paid : Nat) := face - (face - paid)
abbrev handOver (elapsed : Nat) (paid : Bool) := elapsed > 30 ∧ paid = false

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["ולרב", "הונא"]) else
  false

theorem textualCase (face paid : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 8).take 4 = ["שאני", "הכא", "דמיתפסן", "זכותן"] ∧
     (words.drop 18).take 7 = ["מי", "שפרע", "מקצת", "חובו", "והשליש", "את", "שטרו"]) ∧
    (paid ≤ face → exposed face paid = paid) := by
  refine ⟨by decide, ?_⟩
  unfold exposed
  omega

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 32).take 6 = ["עד", "ל'", "יום", "תן", "לו", "שטרו"]) ∧
    (¬ handOver 30 p ∧ (handOver 31 p ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  simp [handOver]

end Talmud.HunasDepositedRights
