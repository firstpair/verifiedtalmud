import VerifiedTalmud.Catalog
/-! 67b:10–12. It compares him to one who touched a creeping animal. The first flag is an accidental emission; the second that the comparison to a creeping animal holds. Just as contact with a creeping animal defiles even when accidental, so an emission defiles even when accidental. -/
namespace Talmud.EmissionLikeCreepingAnimal
open Catalog

def paragraph10 : List String := ["מיתיבי", "בעל", "קרי", "כמגע", "שרץ", "מאי", "לאו", "למחנותם", "לא", "לטומאתם"]
def paragraph11 : List String := ["לטומאתם", "האי", "טומאת", "ערב", "כתיב", "ביה", "והאי", "טומאת", "ערב", "כתיב", "ביה", "אלא", "לאו", "למחנותם"]
def paragraph12 : List String := ["לא", "לעולם", "לטומאתם", "והא", "קמשמע", "לן", "דבעל", "קרי", "כמגע", "שרץ", "מה", "מגע", "שרץ", "מטמא", "באונס", "אף", "בעל", "קרי", "מטמא", "באונס"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev impureEmission (accidental likeSheretz : Bool) := !accidental || likeSheretz

theorem textualCase (s : Bool) :
    ((words.drop 1).take 4 = ["בעל", "קרי", "כמגע", "שרץ"]) ∧
    (impureEmission false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 34).take 10 = ["מה", "מגע", "שרץ", "מטמא", "באונס", "אף", "בעל", "קרי", "מטמא", "באונס"]) ∧
    (impureEmission true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EmissionLikeCreepingAnimal
