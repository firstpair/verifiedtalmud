import VerifiedTalmud.Catalog
/-! 37a:13. Model preservation of previous days only. No assumption is made about crediting the day of labor bleeding. The classifier returns a personal attribution only for the dissenting interruption rule. -/
namespace Talmud.AbayesAttributionOfAnInterruptedCount
open Catalog

def words : List String := ["אמר", "אביי", "נקטינן", "אין", "קושי", "סותר", "בזיבה", "ואי", "משכחת", "תנא", "דאמר", "סותר", "ההוא", "ר\"א", "היא"]

abbrev retained (interrupts : Bool) (days : Nat) := if interrupts then 0 else days
abbrev attribution (interrupts : Bool) := if interrupts then some «rabbi-eliezer-b-hyrcanus» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 1 = ["ר\"א"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 5 = ["נקטינן", "אין", "קושי", "סותר", "בזיבה"]) ∧
    (retained false d = d) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 8 = ["ואי", "משכחת", "תנא", "דאמר", "סותר", "ההוא", "ר\"א", "היא"]) ∧
    (attribution i = some «rabbi-eliezer-b-hyrcanus» ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.AbayesAttributionOfAnInterruptedCount
