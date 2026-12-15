import VerifiedTalmud.Catalog
/-! 67b:5–6. Use the fourfold and fivefold discussion to fix sheep and ox as the initial classes. This is a question about scope. Compare the two proposed scopes on the four named or presupposed classes without adopting the extension as a ruling. -/
namespace Talmud.ExtendingTheOxAnalogyFromShabbat
open Catalog

def paragraph5 : List String := ["ומדת", "תשלומי", "ארבעה", "וחמשה", "וכו':"]
def paragraph6 : List String := ["ואמאי", "נילף", "שור", "שור", "משבת", "מה", "להלן", "חיה", "ועוף", "כיוצא", "בהן", "אף", "כאן", "חיה", "ועוף", "כיוצא", "בהן"]

def words : List String := paragraph5 ++ paragraph6
inductive Kind where | ox | sheep | wild | bird deriving DecidableEq
abbrev proposed (extend : Bool) (k : Kind) := k == .ox || k == .sheep || extend

theorem textualCase  :
    ((words.drop 0).take 4 = ["ומדת", "תשלומי", "ארבעה", "וחמשה"] ∧
     (words.drop 5).take 5 = ["ואמאי", "נילף", "שור", "שור", "משבת"]) ∧
    (proposed false .ox = proposed true .ox ∧ proposed false .sheep = proposed true .sheep) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Kind) :
    ((words.drop 10).take 12 = ["מה", "להלן", "חיה", "ועוף", "כיוצא", "בהן", "אף", "כאן", "חיה", "ועוף", "כיוצא", "בהן"]) ∧
    (proposed true k ≠ proposed false k ↔ k = Kind.wild ∨ k = Kind.bird) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ExtendingTheOxAnalogyFromShabbat
