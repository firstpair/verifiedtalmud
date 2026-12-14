import VerifiedTalmud.Catalog
/-! 11a:19–20. The teaching equates four pairs of contrasting states. A true flag marks a completed act. In the case of the designated maidservant liability follows completion, so the two states are treated alike only when they are the same. -/
namespace Talmud.SheshetEquatedPairs
open Catalog

def paragraph19 : List String := ["תני", "תנא", "קמיה", "דרב", "ששת", "עשו", "גומר", "כמערה", "מתכוין", "כשאין", "מתכוין", "כדרכה", "כשלא", "כדרכה", "ניעור", "כישן"]
def paragraph20 : List String := ["א\"ל", "מאי", "קאמרת", "אי", "בשפחה", "חרופה", "קתני", "אמאי", "עשו", "גומר", "כמערה", "גומר", "בשפחה", "חרופה", "מיחייב", "מערה", "לא", "מיחייב", "ותו", "מתכוין", "כשאינו", "מתכוין", "אי", "מכוונה", "מיחייבא", "אי", "לא", "לא", "מיחייבא"]

def words : List String := paragraph19 ++ paragraph20
abbrev liableMaid (completes : Bool) := completes

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 4).take 1 = ["ששת"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 11 = ["עשו", "גומר", "כמערה", "מתכוין", "כשאין", "מתכוין", "כדרכה", "כשלא", "כדרכה", "ניעור", "כישן"]) ∧
    (k = 4 → 2*k = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 27).take 7 = ["גומר", "בשפחה", "חרופה", "מיחייב", "מערה", "לא", "מיחייב"]) ∧
    (liableMaid a = liableMaid b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SheshetEquatedPairs
