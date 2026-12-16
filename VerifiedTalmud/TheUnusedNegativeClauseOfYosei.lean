import VerifiedTalmud.Catalog
/-! 95b:6. The preceding text names Rabbi Yosei. Take disqualification of the brother-in-law’s wife as given. The positive clause then forces disqualification of his own wife. Under the same premise the negative implication holds for either outcome. It cannot distinguish those outcomes unless the premise changes. -/
namespace Talmud.TheUnusedNegativeClauseOfYosei
open Catalog

def words : List String := ["ואלא", "כי", "היכי", "דאשת", "גיסו", "אסירא", "אשתו", "נמי", "אסירא", "התינח", "כל", "שפוסל", "כל", "שאינו", "פוסל", "מאי", "עבידתיה"]

abbrev proposed951 (other own : Bool) := other = true → own = true
abbrev negative951 (other own : Bool) := other = false → own = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 3 = ["התינח", "כל", "שפוסל"]) else
  false

theorem textualCase (own : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 8 = ["כי", "היכי", "דאשת", "גיסו", "אסירא", "אשתו", "נמי", "אסירא"]) ∧
    (proposed951 true own ↔ own = true) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

theorem consequence (own : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 8 = ["התינח", "כל", "שפוסל", "כל", "שאינו", "פוסל", "מאי", "עבידתיה"]) ∧
    (negative951 true own ∧ (negative951 false own ↔ own = false)) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

end Talmud.TheUnusedNegativeClauseOfYosei
