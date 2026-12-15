import VerifiedTalmud.Catalog
/-! 74b:11–12. Use strict numerical superiority alone and generalize the tie to equal counts. Assume certain identification and an appearance after the alleged death. Test compatibility independently of the witness count. -/
namespace Talmud.WitnessParityAndAReportedDeath
open Catalog

def paragraph11 : List String := ["לוקין", "תרי", "ותרי", "נינהו", "מאי", "חזית", "דסמכת", "אהני", "סמוך", "אהני"]
def paragraph12 : List String := ["אמר", "אביי", "בבא", "הרוג", "ברגליו:"]

def words : List String := paragraph11 ++ paragraph12
abbrev compatible (reportedDead appearsAlive : Bool) := !(reportedDead && appearsAlive)
abbrev preferred (a b : Nat) := b < a

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 11).take 1 = ["אביי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 9 = ["תרי", "ותרי", "נינהו", "מאי", "חזית", "דסמכת", "אהני", "סמוך", "אהני"]) ∧
    (¬ preferred n n ∧ ¬ preferred 2 2) := by
  refine ⟨by decide, ?_⟩
  simp [preferred]

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 10).take 5 = ["אמר", "אביי", "בבא", "הרוג", "ברגליו:"]) ∧
    (compatible d true = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WitnessParityAndAReportedDeath
