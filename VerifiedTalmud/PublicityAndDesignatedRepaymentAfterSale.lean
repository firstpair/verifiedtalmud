import VerifiedTalmud.Catalog
/-! 11b:13–14. Fix the sale and the inability to pay otherwise. True identifies the servant in Rava’s comparison of these two historical cases. Model only collection through this designation. The reply makes publicity relevant to the purchaser’s presumed notice. -/
namespace Talmud.PublicityAndDesignatedRepaymentAfterSale
open Catalog

def paragraph13 : List String := ["הכא", "במאי", "עסקינן", "שעשאו", "אפותיקי", "כדרבא", "דאמר", "רבא", "עשה", "עבדו", "אפותיקי", "ומכרו", "בעל", "חוב", "גובה", "הימנו", "שורו", "אפותיקי", "ומכרו", "אין", "ב\"ח", "גובה", "הימנו"]
def paragraph14 : List String := ["מ\"ט", "הא", "אית", "ליה", "קלא", "והא", "לית", "ליה", "קלא"]

def words : List String := paragraph13 ++ paragraph14
abbrev publicNotice (servant : Bool) := servant
abbrev collect (designated servant : Bool) := designated && publicNotice servant

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 8).take 8 = ["עשה", "עבדו", "אפותיקי", "ומכרו", "בעל", "חוב", "גובה", "הימנו"] ∧
     (words.drop 16).take 7 = ["שורו", "אפותיקי", "ומכרו", "אין", "ב\"ח", "גובה", "הימנו"]) ∧
    (collect true true = true ∧ collect true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 8 = ["הא", "אית", "ליה", "קלא", "והא", "לית", "ליה", "קלא"]) ∧
    (collect d s ≠ d ↔ d = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.PublicityAndDesignatedRepaymentAfterSale
