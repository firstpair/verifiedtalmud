import VerifiedTalmud.Catalog
/-! 12a:5–7. Track original teruma, leaven or drawn water per equal portion, assuming a common unit. The next mixture counts the original share, with no rounding or ruling about the ultimate threshold. Among the four acts compare adding ashes to water, reversing that order, spreading a secondary field of impurity, and separating teruma again after a valid separation. Assume other prerequisites. -/
namespace Talmud.MixedPortionsAndSecondEffects
open Catalog

def paragraph5 : List String := ["מתני׳", "אין", "המדומע", "מדמע", "אלא", "לפי", "חשבון"]
def paragraph6 : List String := ["ואין", "המחומץ", "מחמץ", "אלא", "לפי", "חשבון", "ואין", "המים", "שאובין", "פוסלין", "את", "המקוה", "אלא", "לפי", "חשבון"]
def paragraph7 : List String := ["ואין", "מי", "חטאת", "עושין", "מי", "חטאת", "אלא", "עם", "מתן", "אפר", "ואין", "בית", "הפרס", "עושין", "בית", "הפרס", "ואין", "תרומה", "אחר", "תרומה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def share (parts unit : Nat) := parts * unit
inductive Act where
  | ashesLast | waterLast | secondaryField | secondGift
  deriving DecidableEq
def fresh (a : Act) := a == .ashesLast

theorem textualCase (p q u whole : Nat) :
    ((words.drop 1).take 6 = ["אין", "המדומע", "מדמע", "אלא", "לפי", "חשבון"] ∧
     (words.drop 7).take 6 = ["ואין", "המחומץ", "מחמץ", "אלא", "לפי", "חשבון"] ∧
     (words.drop 13).take 9 = ["ואין", "המים", "שאובין", "פוסלין", "את", "המקוה", "אלא", "לפי", "חשבון"]) ∧
    (share (p+q) u = share p u + share q u ∧ (u < whole → 0 < p → share p u < share p whole)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨Nat.add_mul _ _ _, fun hu hp => Nat.mul_lt_mul_of_pos_left hu hp⟩

theorem consequence (a : Act) :
    ((words.drop 22).take 10 = ["ואין", "מי", "חטאת", "עושין", "מי", "חטאת", "אלא", "עם", "מתן", "אפר"] ∧
     (words.drop 32).take 10 = ["ואין", "בית", "הפרס", "עושין", "בית", "הפרס", "ואין", "תרומה", "אחר", "תרומה"]) ∧
    ((fresh a = true ↔ a ≠ .waterLast ∧ a ≠ .secondaryField ∧ a ≠ .secondGift) ∧ fresh .ashesLast ≠ fresh .waterLast) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MixedPortionsAndSecondEffects
