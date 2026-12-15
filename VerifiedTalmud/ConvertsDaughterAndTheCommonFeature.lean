import VerifiedTalmud.Catalog
/-! 78a:12–14. The first flag marks someone unlike most of the congregation, the second that this difference involves a transgression in formation or in intercourse. Where the transgression aspect is present, the daughter’s unfitness follows the difference from the congregation. The flags are as before. The common feature of the ḥalal and the High Priest includes an aspect of transgression, which the convert lacks, so nothing follows for his daughter whatever his difference from the congregation. -/
namespace Talmud.ConvertsDaughterAndTheCommonFeature
open Catalog

def paragraph12 : List String := ["מה", "לכהן", "גדול", "באלמנה", "שכן", "ביאתו", "בעבירה", "חלל", "יוכיח"]
def paragraph13 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שאינן", "ברוב", "הקהל", "אף", "אני", "אביא", "את", "הגר", "שאינו", "ברוב", "הקהל", "ובתו", "פסולה"]
def paragraph14 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהם", "צד", "עבירה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev unfitByCommon (unlikeMost transgression : Bool) : Bool := unlikeMost && transgression

theorem textualCase (u : Bool) :
    ((words.drop 16).take 6 = ["הצד", "השוה", "שבהן", "שאינן", "ברוב", "הקהל"]) ∧
    (unfitByCommon u true = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    ((words.drop 32).take 9 = ["מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהם", "צד", "עבירה"]) ∧
    (unfitByCommon u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ConvertsDaughterAndTheCommonFeature
