import VerifiedTalmud.Catalog
/-! 61a:10–11. True marks the right foot. Removal reverses precedence so the right shoe stays on longer. Head overrides the side flag. Otherwise the candidate is a foot. Contrast right foot first with head first. -/
namespace Talmud.PrecedenceAndTheOrderOfRemoval
open Catalog

def paragraph10 : List String := ["תנו", "רבנן", "כשהוא", "נועל", "נועל", "של", "ימין", "ואחר", "כך", "נועל", "של", "שמאל", "כשהוא", "חולץ", "חולץ", "של", "שמאל", "ואח\"כ", "חולץ", "של", "ימין"]
def paragraph11 : List String := ["כשהוא", "רוחץ", "רוחץ", "של", "ימין", "ואח\"כ", "רוחץ", "של", "שמאל", "כשהוא", "סך", "סך", "של", "ימין", "ואח\"כ", "של", "שמאל", "והרוצה", "לסוך", "כל", "גופו", "סך", "ראשו", "תחילה", "מפני", "שהוא", "מלך", "על", "כל", "איבריו:"]

def words : List String := paragraph10 ++ paragraph11
abbrev first1973 (remove whole right head : Bool) := if whole then head else !head && (right != remove)

theorem textualCase (r : Bool) :
    ((words.drop 2).take 15 = ["כשהוא", "נועל", "נועל", "של", "ימין", "ואחר", "כך", "נועל", "של", "שמאל", "כשהוא", "חולץ", "חולץ", "של", "שמאל"]) ∧
    (first1973 false false r false ≠ first1973 true false r false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r h : Bool) :
    ((words.drop 30).take 15 = ["כשהוא", "סך", "סך", "של", "ימין", "ואח\"כ", "של", "שמאל", "והרוצה", "לסוך", "כל", "גופו", "סך", "ראשו", "תחילה"]) ∧
    (first1973 false false r h ≠ first1973 false true r h ↔ h = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

end Talmud.PrecedenceAndTheOrderOfRemoval
