import VerifiedTalmud.Catalog
/-! 17a:11–12. From valuations. Take the lesser. -/
namespace Talmud.GiftLikeValuations
open Catalog

def paragraph11 : List String := ["ונילף", "נתינה", "נתינה", "מערכין", "מה", "להלן", "חמשים", "אף", "כאן", "חמשים"]
def paragraph12 : List String := ["חדא", "דתפשתה", "מרובה", "לא", "תפשתה", "תפשתה", "מועט", "תפשתה", "ועוד", "עבד", "מעבד", "הוה", "ליה", "למילף"]

def words : List String := paragraph11 ++ paragraph12
abbrev fifty4896 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["ונילף", "נתינה", "נתינה", "מערכין"]) ∧
    (fifty4896 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["חדא", "דתפשתה", "מרובה", "לא", "תפשתה"]) ∧
    (fifty4896 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftLikeValuations
