import VerifiedTalmud.Catalog
/-! 147b:2. The numbers count people and towels. One person may not, even with ten towels that hold little water, for alone he may come to wring them. Though it holds much water, many people remind one another not to wring it. -/
namespace Talmud.TenTowelsOrTenPeople
open Catalog

def words : List String := ["ונסתפג", "אפילו", "בעשר", "אלונטיות:", "רישא", "רבותא", "קמ\"ל", "וסיפא", "רבותא", "קמ\"ל", "רישא", "רבותא", "קמ\"ל", "דאפילו", "הני", "דלא", "נפישי", "בהו", "מיא", "כיון", "דחד", "הוא", "אתי", "לידי", "סחיטה", "וסיפא", "רבותא", "קמ\"ל", "אפילו", "הני", "דנפישי", "בהו", "מיא", "כיון", "דרבים", "נינהו", "מדכרי", "אהדדי:"]

abbrev mayBringHome (people towels : Nat) : Bool := decide (2 ≤ people) && decide (1 ≤ towels)

theorem textualCase  :
    ((words.drop 0).take 3 = ["ונסתפג", "אפילו", "בעשר"]) ∧
    (mayBringHome 1 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 9 = ["אפילו", "הני", "דנפישי", "בהו", "מיא", "כיון", "דרבים", "נינהו", "מדכרי"]) ∧
    (mayBringHome 10 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenTowelsOrTenPeople
