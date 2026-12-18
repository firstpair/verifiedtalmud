import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62b:8. A marriage arrangement with Rabbi Yose ben Zimra’s household is revised from twelve years of prior study to six and then marriage first.
MODEL: The name marks the household, not a speaker. Compare proposed delays before marriage, taking marriage first as zero delay rather than cancellation of study.
-/
namespace Talmud.StudyBeforeMarriageDelays
open Catalog

def test (v : Person) (d : Nat) := v=«rebbi-yose-b-zemina» ∧ (d=12 ∨ d=6 ∨ d=0)

def attribution8 : List String := ["אזיל", "איעסק", "ליה", "לבריה", "בי", "ר'", "יוסי", "בן", "זימרא", "פסקו", "ליה", "תרתי", "סרי", "שנין", "למיזל", "בבי", "רב", "אחלפוה", "קמיה", "אמר", "להו", "ניהוו", "שית", "שנין", "אחלפוה", "קמיה", "אמר", "להו", "איכניס", "והדר", "איזיל", "הוה", "קא", "מכסיף", "מאבוה", "א\"ל", "בני", "דעת", "קונך", "יש", "בך"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution8.drop 1).take 3 = ["איעסק", "ליה", "לבריה"]) else
  false

theorem criterion (d x : Nat) (q : test «rebbi-yose-b-zemina» d) (h : test «rebbi-yose-b-zemina» x) (s : d<x) :
    (participant «rabi» = true) ∧
    (x-d=6 ∨ x-d=12) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem boundary (d x y : Nat) (q : test «rebbi-yose-b-zemina» d) (h : test «rebbi-yose-b-zemina» x) (k : test «rebbi-yose-b-zemina» y) (s : d<x) (r : x<y) :
    (participant «rabi» = true) ∧
    (d=0 ∧ y=12 ∧ x-d=y-x) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.StudyBeforeMarriageDelays
