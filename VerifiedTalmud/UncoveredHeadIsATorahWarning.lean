import VerifiedTalmud.Catalog
/-! 72a:19. The first flag says the head is uncovered, the second that she is in public. The Gemara says it is a Torah prohibition, from “and he shall uncover the woman’s head”. Same flags. A warning to Jewish women not to go out with an uncovered head. -/
namespace Talmud.UncoveredHeadIsATorahWarning
open Catalog

def words : List String := ["ואיזוהי", "דת", "יהודית", "יוצאה", "וראשה", "פרוע:", "ראשה", "פרוע", "דאורייתא", "היא", "דכתיב", "(במדבר", "ה,", "יח)", "ופרע", "את", "ראש", "האשה", "ותנא", "דבי", "רבי", "ישמעאל", "אזהרה", "לבנות", "ישראל", "שלא", "יצאו", "בפרוע", "ראש", "דאורייתא"]

abbrev torahLevel (headUncovered inPublic : Bool) : Bool := headUncovered && inPublic

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 4 = ["ראשה", "פרוע", "דאורייתא", "היא"]) ∧
    (torahLevel true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 7 = ["אזהרה", "לבנות", "ישראל", "שלא", "יצאו", "בפרוע", "ראש"]) ∧
    (torahLevel u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UncoveredHeadIsATorahWarning
