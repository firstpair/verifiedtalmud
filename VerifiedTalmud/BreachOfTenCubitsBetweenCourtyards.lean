import VerifiedTalmud.Catalog
/-! 87b:2–4. The first flag marks a breach wider than ten cubits, the second that the residents wish to join. A wider breach merges the courtyards, so they make one eiruv whatever they wish. Up to ten cubits the breach is like an entrance: they make two eiruvin, or one if they wish. The mishna is cited against Rabbi Yoḥanan’s view on domains by rabbinic law. -/
namespace Talmud.BreachOfTenCubitsBetweenCourtyards
open Catalog

def paragraph2 : List String := ["והא", "ר'", "יוחנן", "ברשויות", "דרבנן", "נמי", "אמר", "(דתניא)", "כותל", "שבין", "ב'", "חצירות", "גבוה", "י'", "טפחים", "ורוחב", "ארבעה", "מערבין", "שנים", "ואין", "מערבין", "אחד"]
def paragraph3 : List String := ["היו", "בראשו", "פירות", "אלו", "עולין", "מכאן", "ואוכלין", "ואלו", "עולין", "מכאן", "ואוכלין"]
def paragraph4 : List String := ["נפרץ", "הכותל", "עד", "עשר", "אמות", "מערבין", "שנים", "ואם", "רצו", "מערבין", "אחד", "מפני", "שהוא", "כפתח", "יותר", "מכאן", "מערבין", "אחד", "ואין", "מערבין", "שנים"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev eruvin (wide wantOne : Bool) : Nat := if wide then 1 else if wantOne then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 7 = ["יותר", "מכאן", "מערבין", "אחד", "ואין", "מערבין", "שנים"]) ∧
    (eruvin true w = 1) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 6 = ["מערבין", "שנים", "ואם", "רצו", "מערבין", "אחד"]) ∧
    (eruvin false w = (if w then 1 else 2)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BreachOfTenCubitsBetweenCourtyards
