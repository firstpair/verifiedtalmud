import VerifiedTalmud.Catalog
/-! 31a:1. Compare full redemption with borrowed money and partial redemption with personal funds for a consecrated field. Follow the aligned allocation of the permissive baraita to Rabbi Shimon. Consider one departure at a time. -/
namespace Talmud.BorrowingAndPartialFieldRedemption
open Catalog

def words : List String := ["תני", "חדא", "לוה", "וגואל", "וגואל", "לחצאין", "ותניא", "אידך", "אינו", "לוה", "וגואל", "ואינו", "גואל", "לחצאין", "לא", "קשיא", "הא", "רבנן", "והא", "ר\"ש:"]

abbrev allowed (shimon borrowed partialPayment : Bool) := shimon || (!borrowed && !partialPayment)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 1 = ["ר\"ש:"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 4 = ["לוה", "וגואל", "וגואל", "לחצאין"] ∧
     (words.drop 8).take 6 = ["אינו", "לוה", "וגואל", "ואינו", "גואל", "לחצאין"]) ∧
    (allowed s true false = allowed s false true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 6 = ["לא", "קשיא", "הא", "רבנן", "והא", "ר\"ש:"]) ∧
    (allowed s b (!b) = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.BorrowingAndPartialFieldRedemption
