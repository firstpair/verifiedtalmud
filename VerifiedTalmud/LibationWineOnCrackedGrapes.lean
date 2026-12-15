import VerifiedTalmud.Catalog
/-! 66a:4–5. The flags mark wine that imparts flavor and a rule that any amount forbids. The first reading takes new wine on grapes and asks whether the mishna forbids even without flavor, by any amount. The principle speaks of imparting flavor, so the mishna deals with flavor: where the wine imparts flavor the grapes are forbidden, and where neither flavor nor an any-amount rule applies they are permitted. -/
namespace Talmud.LibationWineOnCrackedGrapes
open Catalog

def paragraph4 : List String := ["תנן", "יין", "נסך", "שנפל", "ע\"ג", "ענבים", "כו'", "קס\"ד", "חמרא", "חדתא", "בענבי", "מאי", "לאו", "בנ\"ט", "לא", "במשהו"]
def paragraph5 : List String := ["הא", "מדקתני", "סיפא", "זה", "הכלל", "כל", "שבהנאתו", "בנותן", "טעם", "אסור", "כל", "שאין", "בהנאתו", "בנותן", "טעם", "מותר", "מכלל", "דבנותן", "טעם", "עסקינן"]

def words : List String := paragraph4 ++ paragraph5
abbrev grapesForbidden (impartsFlavor anyAmountRule : Bool) : Bool := impartsFlavor || anyAmountRule

theorem textualCase (f : Bool) :
    ((words.drop 8).take 3 = ["חמרא", "חדתא", "בענבי"]) ∧
    (grapesForbidden f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    ((words.drop 21).take 5 = ["כל", "שבהנאתו", "בנותן", "טעם", "אסור"]) ∧
    (grapesForbidden true a = true ∧ grapesForbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LibationWineOnCrackedGrapes
