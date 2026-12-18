import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 56b:25–26. The first flag marks that the school expounds the verse, the second that a mitzva is written separately in the Torah. If it expounds the verse, every mitzva derived from it is included, even the blessing of God and courts. Each mitzva on its list is written separately in the Torah, so it is included without the exposition. -/
namespace Talmud.MenashesListWithoutAndCommanded
open Catalog

def paragraph25 : List String := ["תנא", "דבי", "מנשה", "אי", "דריש", "ויצו", "אפילו", "הנך", "נמי", "אי", "לא", "דריש", "ויצו", "הני", "מנא", "ליה"]
def paragraph26 : List String := ["לעולם", "לא", "דריש", "ויצו", "הני", "כל", "חדא", "וחדא", "באפי", "נפשיה", "כתיבא", "ע\"ז", "וגילוי", "עריות"]

def words : List String := paragraph25 ++ paragraph26
abbrev included (expounds writtenSeparately : Bool) : Bool := expounds || writtenSeparately


def participant (p : Person) : Bool :=
  if p = «school-of-menashe-sanhedrin» then decide ((paragraph25.drop 1).take 2 = ["דבי", "מנשה"]) else
  false

theorem textualCase (w : Bool) :
    (participant «school-of-menashe-sanhedrin» = true) ∧
    (((words.drop 3).take 6 = ["אי", "דריש", "ויצו", "אפילו", "הנך", "נמי"]) ∧
    (included true w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (participant «school-of-menashe-sanhedrin» = true) ∧
    (((words.drop 20).take 7 = ["הני", "כל", "חדא", "וחדא", "באפי", "נפשיה", "כתיבא"]) ∧
    (included false w = w)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MenashesListWithoutAndCommanded
