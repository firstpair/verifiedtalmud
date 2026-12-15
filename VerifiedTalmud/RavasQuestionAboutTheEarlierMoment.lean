import VerifiedTalmud.Catalog
/-! 43a:20. The opening identifies the earlier moment of separation. Immersion for conversion appears on Niddah 43b:1. Assume the premise on 43b:2 that the earlier moment governs in the Torah case. Compare extending it to the rabbinic case with limiting it to the former. -/
namespace Talmud.RavasQuestionAboutTheEarlierMoment
open Catalog

def words : List String := ["בעי", "רבא", "עובדת", "כוכבים", "זבה", "שנעקרו", "מימי", "רגליה"]

abbrev speaker := «rava»
abbrev followEarlier (uniform torah : Bool) := uniform || torah

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["בעי", "רבא", "עובדת", "כוכבים", "זבה", "שנעקרו", "מימי", "רגליה"]) ∧
    (speaker = «rava» ∧ words.drop 5 = ["שנעקרו","מימי","רגליה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["בעי", "רבא"]) ∧
    (followEarlier true t ≠ followEarlier false t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RavasQuestionAboutTheEarlierMoment
