import VerifiedTalmud.Catalog
/-! 105a:15. Rabban Yoḥanan ben Zakkai suggested they descended from Eli, whose house was told its increase would die as men. The first flag is descent from Eli; the second Torah study. They lived, and were called the family of Yoḥanan after him. -/
namespace Talmud.FamilyThatDiedAtEighteen
open Catalog

def words : List String := ["ת\"ר", "משפחה", "אחת", "היתה", "בירושלים", "שהיו", "מתים", "כבן", "שמנה", "עשרה", "שנה", "באו", "והודיעו", "את", "רבן", "יוחנן", "בן", "זכאי", "אמר", "להם", "שמא", "ממשפחת", "עלי", "אתם", "שנא'", "(שמואל", "א", "ב,", "לג)", "וכל", "מרבית", "ביתך", "ימותו", "אנשים", "לכו", "ועסקו", "בתורה", "ותחיו", "הלכו", "ועסקו", "בתורה", "וחיו", "והיו", "קורין", "אותן", "משפחת", "יוחנן", "על", "שמו"]

abbrev diesYoung (eliFamily studies : Bool) := eliFamily && !studies

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 14).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «eli» then decide ((words.drop 21).take 2 = ["ממשפחת", "עלי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «eli» = true ∧
     (words.drop 20).take 4 = ["שמא", "ממשפחת", "עלי", "אתם"]) ∧
    (diesYoung true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «eli» = true ∧
     (words.drop 38).take 4 = ["הלכו", "ועסקו", "בתורה", "וחיו"]) ∧
    (diesYoung f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FamilyThatDiedAtEighteen
