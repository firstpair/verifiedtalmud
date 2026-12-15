import VerifiedTalmud.Catalog
/-! 28b:7. The first flag marks recitation of the full hallel, the second the New Moon. They skipped passages, so the recitation was not the full hallel and he did not stop them: a custom of their fathers. The first flag marks an individual, the second that he began. An individual should not begin; if he did, he finishes. -/
namespace Talmud.SkippingHallelOnTheNewMoon
open Catalog

def words : List String := ["רב", "איקלע", "לבבל", "חזינהו", "דקא", "קרו", "הלילא", "בריש", "ירחא", "סבר", "לאפסוקינהו", "כיון", "דחזא", "דקא", "מדלגי", "דלוגי", "אמר", "שמע", "מינה", "מנהג", "אבותיהם", "בידיהם", "תנא", "יחיד", "לא", "יתחיל", "ואם", "התחיל", "גומר:"]

abbrev stopThem (fullHallel newMoon : Bool) : Bool := fullHallel && newMoon
abbrev mustFinish (individual began : Bool) : Bool := individual && began

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "איקלע", "לבבל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 5 = ["כיון", "דחזא", "דקא", "מדלגי", "דלוגי"]) ∧
    (stopThem false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 23).take 5 = ["יחיד", "לא", "יתחיל", "ואם", "התחיל"]) ∧
    (mustFinish true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SkippingHallelOnTheNewMoon
