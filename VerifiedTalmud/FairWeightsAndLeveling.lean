import VerifiedTalmud.Catalog
/-! 89b:4–6. Model the two leveler materials by weight. Metal is separately excluded from the weights themselves. A swift pass leaves too much merchandise and gradual scraping takes too much away. -/
namespace Talmud.FairWeightsAndLeveling
open Catalog

def paragraph4 : List String := ["ת\"ר", "אין", "עושין", "משקלות", "לא", "של", "בעץ", "ולא", "של", "אבר", "ולא", "של", "גיסטרון", "ולא", "של", "שאר", "מיני", "מתכות", "אבל", "עושה", "הוא", "של", "צונמא", "ושל", "זכוכית"]
def paragraph5 : List String := ["ת\"ר", "אין", "עושין", "המחק", "של", "דלעת", "מפני", "שהוא", "קל", "ולא", "של", "מתכת", "מפני", "שהוא", "מכביד", "אבל", "עושהו", "של", "זית", "ושל", "אגוז", "של", "שקמה", "ושל", "אשברוע"]
def paragraph6 : List String := ["ת\"ר", "אין", "עושין", "את", "המחק", "צדו", "אחד", "עב", "וצדו", "אחד", "קצר", "לא", "ימחוק", "בבת", "אחת", "שהמוחק", "בבת", "אחת", "רע", "למוכר", "ויפה", "ללוקח", "ולא", "ימחוק", "מעט", "מעט", "שרע", "ללוקח", "ויפה", "למוכר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
inductive Bias where | sellerLoss | buyerLoss | neither deriving DecidableEq
abbrev material (light heavy : Bool) := if light then Bias.sellerLoss else if heavy then Bias.buyerLoss else Bias.neither
abbrev stroke (quick : Bool) := if quick then Bias.sellerLoss else Bias.buyerLoss

theorem textualCase  :
    ((words.drop 1).take 6 = ["אין", "עושין", "משקלות", "לא", "של", "בעץ"] ∧
     (words.drop 26).take 14 = ["אין", "עושין", "המחק", "של", "דלעת", "מפני", "שהוא", "קל", "ולא", "של", "מתכת", "מפני", "שהוא", "מכביד"]) ∧
    (material true false ≠ .neither ∧ material false true ≠ .neither ∧ material true false ≠ material false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (q : Bool) :
    ((words.drop 61).take 4 = ["לא", "ימחוק", "בבת", "אחת"] ∧
     (words.drop 72).take 4 = ["ולא", "ימחוק", "מעט", "מעט"]) ∧
    (stroke q = material true false ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.FairWeightsAndLeveling
