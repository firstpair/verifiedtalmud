import VerifiedTalmud.Catalog
/-! 79a:8–11. The first flag says the bath is found deficient now, the second that the person who immersed is presumed impure. With both, everything done on its account is impure retroactively. At the bath two factors weaken purity; with the girl who has come of age only one weakens the father’s betrothal, so the bath case is not a precedent. -/
namespace Talmud.TwoWeakeningsAtTheMikveh
open Catalog

def paragraph8 : List String := ["ושמואל", "מאי", "שנא", "ממקוה", "דתנן", "מקוה", "שנמדד", "ונמצא", "חסר", "כל", "טהרות", "שנעשו", "על", "גביו", "למפרע", "בין", "ברשות", "היחיד", "בין", "ברשות", "הרבים", "טמאות"]
def paragraph9 : List String := ["שאני", "התם", "דאיכא", "למימר", "העמד", "טמא", "על", "חזקתו", "ואימר", "לא", "טבל"]
def paragraph10 : List String := ["אדרבה", "העמד", "מקוה", "על", "חזקתו", "ואימר", "לא", "חסר", "הרי", "חסר", "לפניך", "הכא", "נמי", "הרי", "בוגרת", "לפניך", "השתא", "הוא", "דבגרה", "התם", "נמי", "השתא", "הוא", "דחסר"]
def paragraph11 : List String := ["התם", "תרתי", "לריעותא", "הכא", "חדא", "לריעותא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev retroactivelyImpure (deficientNow presumedImpure : Bool) : Bool := deficientNow && presumedImpure

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["ושמואל", "מאי", "שנא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 6 = ["כל", "טהרות", "שנעשו", "על", "גביו", "למפרע"]) ∧
    (retroactivelyImpure true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (d p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 57).take 6 = ["התם", "תרתי", "לריעותא", "הכא", "חדא", "לריעותא"]) ∧
    (retroactivelyImpure d false = false ∧ retroactivelyImpure false p = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.TwoWeakeningsAtTheMikveh
