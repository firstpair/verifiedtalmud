import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:2. Represent the number of simultaneous instances in the proposed example. One can be found and a pair cannot. This models the distinction used to retain the general rules attributed to Rabbi. The passage moves from a single instance to a pair. Generalize the threshold by asking for one more example at a time. -/
namespace Talmud.OneCaseButNotThePair
open Catalog

def words : List String := ["אלא", "לרבי", "הני", "כללי", "לית", "ליה", "רב", "אדא", "קרחינא", "קמיה", "דרב", "כהנא", "אמר", "משמיה", "דרבא", "לעולם", "אית", "ליה", "לרבי", "הני", "כללי", "והכי", "קא\"ל", "אמו", "אנוסת", "אביו", "בחדא", "משכחת", "לה", "בתרתי", "לא", "קמשכחת", "לה"]


def instanceFound (available required : Nat) := required ≤ available

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-karhina» then decide ((words.drop 6).take 3 = ["רב", "אדא", "קרחינא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 9).take 3 = ["קמיה", "דרב", "כהנא"]) else
  if p = «rava» then decide ((words.drop 13).take 2 = ["משמיה", "דרבא"]) else
  if p = «rabi» then decide ((words.drop 16).take 3 = ["אית", "ליה", "לרבי"]) else
  false

theorem oneWithoutTwo (n : Nat) :
    (inPassage «rav-adda-karhina» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 9 = ["רב", "אדא", "קרחינא", "קמיה", "דרב", "כהנא", "אמר", "משמיה", "דרבא"] ∧
     (words.drop 15).take 6 = ["לעולם", "אית", "ליה", "לרבי", "הני", "כללי"] ∧
     (words.drop 26).take 7 = ["בחדא", "משכחת", "לה", "בתרתי", "לא", "קמשכחת", "לה"]) ∧
    ((instanceFound n 1 ∧ ¬instanceFound n 2) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold instanceFound
  omega

theorem generalThreshold (n k : Nat) :
    (inPassage «rav-adda-karhina» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 7 = ["בחדא", "משכחת", "לה", "בתרתי", "לא", "קמשכחת", "לה"]) ∧
    ((instanceFound n k ∧ ¬instanceFound n (k+1)) ↔ k = n) := by
  refine ⟨by decide, ?_⟩
  unfold instanceFound
  omega

end Talmud.OneCaseButNotThePair
