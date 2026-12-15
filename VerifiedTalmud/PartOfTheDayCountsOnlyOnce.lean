import VerifiedTalmud.Catalog
/-! 55a:11. Ravina says the principle is applied once, not twice. The first flag says the place is Judea, the second that the day is the fourteenth. Ravina holds Rabbi Yehuda speaks of Judea. -/
namespace Talmud.PartOfTheDayCountsOnlyOnce
open Catalog

def words : List String := ["רבינא", "אמר", "לעולם", "ביהודה", "ובהשרשה", "חד", "מקצת", "היום", "ככולו", "אמרינן", "תרי", "מקצת", "היום", "ככולו", "לא", "אמרינן:"]

abbrev usesAllowed (times : Nat) : Bool := decide (times ≤ 1)
abbrev laborBanned (inJudea onFourteenth : Bool) : Bool := inJudea && onFourteenth

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 10 = ["חד", "מקצת", "היום", "ככולו", "אמרינן", "תרי", "מקצת", "היום", "ככולו", "לא"]) ∧
    (usesAllowed 1 = true ∧ usesAllowed 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 2 = ["לעולם", "ביהודה"]) ∧
    (laborBanned true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PartOfTheDayCountsOnlyOnce
