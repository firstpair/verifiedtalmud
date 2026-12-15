import VerifiedTalmud.Catalog
/-! 151b:12. The first flag marks a gift of part of his estate, the second a gift made in contemplation of death. A partial gift needs an act of acquisition; one made in contemplation of death does not. The first flag marks his death, the second a gift made in contemplation of death. That holds only if he died; if he recovered he retracts, even with an act of acquisition. -/
namespace Talmud.DyingMansGiftAndRecovery
open Catalog

def words : List String := ["והלכתא", "מתנת", "שכיב", "מרע", "במקצת", "בעיא", "קנין", "ואע\"ג", "דמת", "מצוה", "מחמת", "מיתה", "לא", "בעיא", "קנין", "והוא", "דמת", "עמד", "חוזר", "ואף", "על", "גב", "דקנו", "מיניה"]

abbrev needsKinyan (partGift contemplatingDeath : Bool) : Bool := partGift && !contemplatingDeath
abbrev giftStands (died contemplatingDeath : Bool) : Bool := died || !contemplatingDeath

theorem textualCase  :
    ((words.drop 1).take 6 = ["מתנת", "שכיב", "מרע", "במקצת", "בעיא", "קנין"]) ∧
    (needsKinyan true false = true ∧ needsKinyan true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 17).take 7 = ["עמד", "חוזר", "ואף", "על", "גב", "דקנו", "מיניה"]) ∧
    (giftStands false true = false ∧ giftStands true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DyingMansGiftAndRecovery
