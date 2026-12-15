import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64a:2. Represent Rabbi Avin HaLevi’s maxim as a response by the moment to the person. The moment yields in turn. The two choices in the maxim have distinct responses. -/
namespace Talmud.AvinOnYieldingToTheMoment
open Catalog

def words : List String := ["אמר", "ר'", "אבין", "הלוי", "כל", "הדוחק", "את", "השעה", "שעה", "דוחקתו", "וכל", "הנדחה", "מפני", "השעה", "שעה", "נדחת", "מפניו"]

inductive Response where | press | yieldTime deriving DecidableEq
open Response
abbrev returned (r : Response) := match r with | press => press | yieldTime => yieldTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-halevi» then decide ((words.drop 1).take 3 = ["ר'", "אבין", "הלוי"]) else
  false

theorem textualCase (r : Response) :
    (inPassage «rabbi-avin-halevi» = true ∧
     (words.drop 4).take 6 = ["כל", "הדוחק", "את", "השעה", "שעה", "דוחקתו"]) ∧
    (returned r = press ↔ r = press) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-avin-halevi» = true ∧
     (words.drop 10).take 7 = ["וכל", "הנדחה", "מפני", "השעה", "שעה", "נדחת", "מפניו"]) ∧
    (returned yieldTime = yieldTime ∧ returned yieldTime ≠ returned press) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvinOnYieldingToTheMoment
