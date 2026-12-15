import VerifiedTalmud.Catalog
/-! 114a:28–29. The first flag marks an armed bandit, the second Rabbi’s view that a thief is like a robber. The thief of the baraita is an armed bandit, who is a robber, following Rabbi Shimon, for whom a robber’s victim despairs. Rabbi Shimon here is taken to be Rabbi Shimon bar Yoḥai. The first flag marks an armed bandit, the second Rabbi’s view. Alternatively the baraita is Rabbi’s, who says a thief is like a robber, so even an unarmed thief counts. -/
namespace Talmud.ArmedBanditAndThiefLikeRobber
open Catalog

def paragraph28 : List String := ["הכא", "נמי", "בלסטים", "מזויין", "ור'", "שמעון", "היא", "אי", "הכי", "היינו", "גזלן", "תרי", "גווני", "גזלן"]
def paragraph29 : List String := ["ואי", "בעית", "אימא", "הא", "מתניתא", "רבי", "היא", "דתניא", "רבי", "אמר", "גנב", "כגזלן"]

def words : List String := paragraph28 ++ paragraph29
abbrev robberLike (armed rabbiView : Bool) : Bool := armed || rabbiView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["ור'", "שמעון", "היא"]) else
  if p = «rabi» then decide ((words.drop 22).take 3 = ["רבי", "אמר", "גנב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["הכא", "נמי", "בלסטים", "מזויין"]) ∧
    (robberLike true r = true ∧ robberLike false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 22).take 4 = ["רבי", "אמר", "גנב", "כגזלן"]) ∧
    (robberLike false true = true ∧ robberLike a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ArmedBanditAndThiefLikeRobber
