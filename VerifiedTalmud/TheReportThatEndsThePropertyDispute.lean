import VerifiedTalmud.Catalog
/-! 38b:12. Use Rav and Shmuel’s positions at 38b:11 and the limitation in 38b:12. True in the second argument denotes Shmuel’s permission in the absence of a report. The variable describes the view before news of death arrives. Test appointment alone, without assuming the report establishes title. -/
namespace Talmud.TheReportThatEndsThePropertyDispute
open Catalog

def words : List String := ["בששמעו", "בו", "שמת", "כ\"ע", "לא", "פליגי", "דמורידין"]

def context38bp11 : List String := ["אתמר", "שבוי", "שנשבה", "רב", "אמר", "אין", "מורידין", "קרוב", "לנכסיו", "שמואל", "אמר", "מורידין", "קרוב", "לנכסיו"]
abbrev appoint1991 (report permissive : Bool) := report || permissive
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context38bp11.drop 3).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context38bp11.drop 9).take 1 = ["שמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["בששמעו", "בו", "שמת", "כ\"ע", "לא", "פליגי", "דמורידין"]) ∧
    ((appoint1991 r false && appoint1991 r true) = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["בששמעו", "בו", "שמת", "כ\"ע", "לא", "פליגי", "דמורידין"]) ∧
    (appoint1991 false p ≠ appoint1991 true p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheReportThatEndsThePropertyDispute
