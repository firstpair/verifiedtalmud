import VerifiedTalmud.Catalog
/-! 28a:27–28. Rabbi Shimon (bar Yoḥai, the mishna’s ר״ש): lambs come first almost everywhere; the numbers count verses listing lambs first and goats first, and if only lambs came first one would rank them higher. One verse puts the lamb after the goat (“if he brings a lamb”) and one puts the pigeon before the dove, so each order occurs and the kinds are of equal worth. -/
namespace Talmud.LambsBeforeGoatsDovesBeforePigeons
open Catalog

def paragraph27 : List String := ["מתני׳", "ר\"ש", "אומר", "כבשים", "קודמין", "את", "העזים", "בכל", "מקום", "יכול", "מפני", "שהן", "מובחרים", "מהם", "ת\"ל", "(ויקרא", "ד,", "לב)", "ואם", "כבש", "יביא", "קרבנו", "לחטאת", "מלמד", "ששניהם", "שקולין"]
def paragraph28 : List String := ["תורין", "קודמין", "לבני", "יונה", "בכל", "מקום", "יכול", "מפני", "שהן", "מובחרים", "מהן", "תלמוד", "לומר", "((ויקרא", "יב,", "ו)", "תור", "ובני)", "יונה", "או", "תור", "לחטאת", "מלמד", "ששניהם", "שקולין"]

def words : List String := paragraph27 ++ paragraph28
abbrev equalRank (lambFirstVerses goatFirstVerses : Nat) : Bool := decide (lambFirstVerses > 0 ∧ goatFirstVerses > 0)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 6 = ["כבשים", "קודמין", "את", "העזים", "בכל", "מקום"]) ∧
    (equalRank 5 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 6 = ["תורין", "קודמין", "לבני", "יונה", "בכל", "מקום"]) ∧
    (equalRank 5 1 = true ∧ equalRank 1 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LambsBeforeGoatsDovesBeforePigeons
