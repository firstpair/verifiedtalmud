import VerifiedTalmud.Catalog
/-! 114a:8–10. The Rabbis’ exemption might rest on blemished animals being repulsive, and for doves, which are not, they might agree with Rabbi Shimon. ר"ש in this mishna is read as Rabbi Shimon bar Yoḥai, the project convention. Flags: the mishna teaches blemished animals; it teaches doves. Had the mishna taught only the two cases with a disqualification in the animal itself, one might think the Rabbis agree for a disqualification from outside. With two of the three cases taught a doubt remains; with all three, none. -/
namespace Talmud.WhyAllThreeCasesAreNeeded
open Catalog

def paragraph8 : List String := ["וצריכי", "דאי", "תנא", "בעלי", "מומין", "משום", "דמאיסי", "אבל", "תורין", "דלא", "מאיסי", "אימא", "(לא)", "דמודו", "ליה", "לר\"ש"]
def paragraph9 : List String := ["ואי", "תנא", "תורין", "משום", "דלא", "חזי", "ואידחו", "אבל", "בעלי", "מומין", "דאיחזו", "ואידחו", "אימא", "(לא)", "דמודה", "להו", "ר\"ש", "לרבנן"]
def paragraph10 : List String := ["ואי", "תנא", "הני", "תרתי", "משום", "דפסולא", "דגופייהו", "אבל", "אותו", "ואת", "בנו", "דפסולא", "מעלמא", "קאתי", "לה", "אימא", "מודו", "ליה", "רבנן", "לר\"ש", "צריכא:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev wouldAgree (taughtBlemished taughtDoves : Bool) : Bool := taughtBlemished && !taughtDoves
abbrev doubtRemains (taught total : Nat) : Bool := decide (taught < total)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 1 = ["לר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 6 = ["משום", "דמאיסי", "אבל", "תורין", "דלא", "מאיסי"]) ∧
    (wouldAgree true false = true ∧ wouldAgree true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 34).take 4 = ["ואי", "תנא", "הני", "תרתי"]) ∧
    (doubtRemains 2 3 = true ∧ doubtRemains 3 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyAllThreeCasesAreNeeded
