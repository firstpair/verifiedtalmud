import VerifiedTalmud.Catalog
/-! 141b:19. Classify the four pairings of the Mishnah by the accompanying item. Keep later qualifications about carrying separate. Impure teruma accompanies either pure teruma or ordinary food. Restrict the partition to the examples listed. -/
namespace Talmud.CarryingTogetherInTheBasketMishnah
open Catalog

def words : List String := ["מתני׳", "נוטל", "אדם", "את", "בנו", "והאבן", "בידו", "וכלכלה", "והאבן", "בתוכה", "ומטלטלין", "תרומה", "טמאה", "עם", "הטהורה", "ועם", "החולין"]

inductive Pairing where | childStone | basketStone | pureTeruma | ordinaryFood deriving DecidableEq
open Pairing
abbrev hasStone (p : Pairing) := p = childStone ∨ p = basketStone
abbrev hasImpureTeruma (p : Pairing) := p = pureTeruma ∨ p = ordinaryFood

theorem textualCase  :
    ((words.drop 1).take 9 = ["נוטל", "אדם", "את", "בנו", "והאבן", "בידו", "וכלכלה", "והאבן", "בתוכה"]) ∧
    (hasStone childStone ∧ hasStone basketStone ∧ childStone ≠ basketStone) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Pairing) :
    ((words.drop 10).take 7 = ["ומטלטלין", "תרומה", "טמאה", "עם", "הטהורה", "ועם", "החולין"]) ∧
    (hasImpureTeruma p ↔ ¬ hasStone p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CarryingTogetherInTheBasketMishnah
