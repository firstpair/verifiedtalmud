import VerifiedTalmud.Catalog
/-! 24b:9–10. The flags mark Rabbi Shimon’s view and that both “finger” and “priest” are written for the rite. In the mishna receiving with the left hand is unfit; Rabbi Shimon declares it fit. ר״ש of the mishna is taken to be Rabbi Shimon bar Yoḥai. Rabbi Shimon requires two terms, “finger” and “priest”, to require the right hand; receiving has only “priest”, so the left hand is fit, but a rite with both terms needs the right hand. -/
namespace Talmud.ReceivingWithTheLeftHand
open Catalog

def paragraph9 : List String := ["והרי", "קבלה", "דכתב", "בהו", "כהונה", "ודבר", "המעכב", "בכפרה", "הוא", "ותנן", "קבל", "בשמאל", "פסול", "ור\"ש", "מכשיר"]
def paragraph10 : List String := ["ר\"ש", "תרתי", "בעי"]

def words : List String := paragraph9 ++ paragraph10
abbrev fitWithLeft (simeonView twoTerms : Bool) : Bool := simeonView && !twoTerms

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 4 = ["ותנן", "קבל", "בשמאל", "פסול"]) ∧
    (fitWithLeft false t = false ∧ fitWithLeft true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 2 = ["תרתי", "בעי"]) ∧
    (fitWithLeft true true = false ∧ fitWithLeft s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReceivingWithTheLeftHand
