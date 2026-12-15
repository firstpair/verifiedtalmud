import VerifiedTalmud.Catalog
/-! 30b:15–17. Model the default majority principle. The anonymous and explicit formulations express the same position. Support represents the apparent scriptural argument for Rabbi Yishmael. The alternative without repetition models the suggested hesitation only. -/
namespace Talmud.WhyRepeatTheMajorityView
open Catalog

def paragraph15 : List String := ["וחכ\"א", "אחד", "בריית", "זכר", "ואחד", "בריית", "נקבה", "וכו'", "חכמים", "היינו", "ת\"ק"]
def paragraph16 : List String := ["וכי", "תימא", "למסתמא", "רישא", "כרבנן", "ויחיד", "ורבים", "הלכה", "כרבים", "פשיטא"]
def paragraph17 : List String := ["מהו", "דתימא", "מסתברא", "טעמא", "דרבי", "ישמעאל", "דקמסייע", "ליה", "קראי", "קמ\"ל"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev chooseMajority (explicit support : Bool) := explicit || !support

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 25).take 2 = ["דרבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 3 = ["חכמים", "היינו", "ת\"ק"] ∧
     (words.drop 16).take 5 = ["ויחיד", "ורבים", "הלכה", "כרבים", "פשיטא"]) ∧
    (chooseMajority false false = chooseMajority true false ∧ chooseMajority false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 10 = ["מהו", "דתימא", "מסתברא", "טעמא", "דרבי", "ישמעאל", "דקמסייע", "ליה", "קראי", "קמ\"ל"]) ∧
    (chooseMajority true s ≠ chooseMajority false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhyRepeatTheMajorityView
