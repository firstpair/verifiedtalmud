import VerifiedTalmud.Catalog
/-! 81a:8. The passage offers separate resolutions by moisture, side and user. Each flag records its own reading of the objection. This is a comparison of the text’s alternatives only. Hold moisture and side fixed and vary whose stone it was. Only the last answer changes. -/
namespace Talmud.ThreeAnswersAboutTheUsedStone
open Catalog

def words : List String := ["מיתיבי", "עשרה", "דברים", "מביאין", "את", "האדם", "לידי", "תחתוניות", "ואלו", "הן", "האוכל", "עלי", "קנים", "ועלי", "גפנים", "ולולבי", "גפנים", "ומוריגי", "בהמה", "בלא", "מלח", "ושדרו", "של", "דג", "ודג", "מליח", "שלא", "בישל", "כל", "צורכו", "והשותה", "שמרי", "יין", "והמקנח", "בסיד", "ובחרסית", "(בצרור", "שקינח", "בו", "חברו", "ויש", "אומרים", "אף", "התולה", "עצמו", "בבית", "הכסא", "לא", "קשיא", "הא", "בלח", "הא", "ביבש", "ואיבעית", "אימא", "כאן", "מצד", "אחד", "וכאן", "מב'", "צדדין", "ואיבעית", "אימא", "הא", "דידיה", "הא", "דחבריה"]

abbrev readings857 (wet sameSide other : Bool) := [wet, sameSide, other]

theorem textualCase (w s o : Bool) :
    ((words.drop 49).take 4 = ["הא", "בלח", "הא", "ביבש"] ∧
     (words.drop 55).take 6 = ["כאן", "מצד", "אחד", "וכאן", "מב'", "צדדין"] ∧
     (words.drop 63).take 4 = ["הא", "דידיה", "הא", "דחבריה"]) ∧
    (readings857 w s o = [true,true,true] ↔ w = true ∧ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> cases o <;> decide

theorem consequence  :
    ((words.drop 61).take 6 = ["ואיבעית", "אימא", "הא", "דידיה", "הא", "דחבריה"]) ∧
    (∃ a b : List Bool, a = readings857 false false true ∧ b = readings857 false false false ∧ a.take 2 = b.take 2 ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  exact ⟨_, _, rfl, rfl, rfl, by decide⟩

end Talmud.ThreeAnswersAboutTheUsedStone
