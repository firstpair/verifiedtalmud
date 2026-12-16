import VerifiedTalmud.Catalog
/-! 55a:4–5. The objection concerns prolonged suspension. The first field marks that combination. The reply assigns the two statements to opposite postures. This tracks the argument only. -/
namespace Talmud.DurationAndPostureInTheObjection
open Catalog

def paragraph4 : List String := ["והמאריך", "בבית", "הכסא", "מעליותא", "הוא", "והתניא", "עשרה", "דברים", "מביאין", "את", "האדם", "לידי", "תחתוניות", "האוכל", "עלי", "קנים", "ועלי", "גפנים", "ולולבי", "גפנים", "ומוריגי", "בהמה", "ושדרו", "של", "דג", "ודג", "מליח", "שאינו", "מבושל", "כל", "צרכו", "והשותה", "שמרי", "יין", "והמקנח", "בסיד", "ובחרסית", "והמקנח", "בצרור", "שקנח", "בו", "חבירו", "וי\"א", "אף", "התולה", "עצמו", "בבית", "הכסא", "יותר", "מדאי"]
def paragraph5 : List String := ["לא", "קשיא", "הא", "דמאריך", "ותלי", "הא", "דמאריך", "ולא", "תלי"]

def words : List String := paragraph4 ++ paragraph5
abbrev readings397 (long suspended : Bool) := (long && suspended, long && !suspended)

theorem textualCase  :
    ((words.drop 42).take 8 = ["וי\"א", "אף", "התולה", "עצמו", "בבית", "הכסא", "יותר", "מדאי"]) ∧
    ((readings397 true true).1 = true ∧ (readings397 true false).1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 52).take 7 = ["הא", "דמאריך", "ותלי", "הא", "דמאריך", "ולא", "תלי"]) ∧
    ((readings397 true s).1 ≠ (readings397 true s).2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DurationAndPostureInTheObjection
