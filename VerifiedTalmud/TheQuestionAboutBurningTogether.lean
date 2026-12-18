import VerifiedTalmud.Catalog
import VerifiedTalmud.TerumaExposure
/-! 20b:9. Rabbi Yosei son of Rabbi Ḥanina compares two reports. Use Rabbi Yehoshua’s target condition in the following barrel example at 20b:10. This describes exposure without direct contact. Take joint burning as direct action and the comparator as allowing only indirect causation. As clarified in 20b:11, the contradiction also needs a single account of Rabbi Yehoshua. -/
namespace Talmud.TheQuestionAboutBurningTogether
open Catalog

def words : List String := ["רבי", "יוסי", "בר'", "חנינא", "רמי", "תרומה", "אפיסחא", "ומשני", "מי", "אמר", "ר'", "יהושע", "שתיהן", "כאחת"]

abbrev exposed1306 (hidden covered : Prop) := Talmud.TerumaExposure.expose «rabbi-yehoshua-b-hananyah» hidden covered
abbrev conflict1306 (jointBurning indirectOnly sameReport : Bool) := jointBurning = true ∧ indirectOnly = true ∧ sameReport = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 10).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 4 = ["רמי", "תרומה", "אפיסחא", "ומשני"]) ∧
    (exposed1306 False False ∧ ¬ exposed1306 True False) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨rfl, id, id⟩, fun h => h.2.1 trivial⟩

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 6 = ["מי", "אמר", "ר'", "יהושע", "שתיהן", "כאחת"]) ∧
    (conflict1306 true true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheQuestionAboutBurningTogether
