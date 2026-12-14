import VerifiedTalmud.Catalog
/-! 68b:18–20. A zav will not be confused with one who had an emission. The first flag says the cases look alike, the second that both rest on the same authority; the nazirite under boughs fails the second, since rabbinic law is not confused with Torah law. A doubtful sighting could be confused with a certain one; the cases are alike and on one level, so the decree applies, unlike either case above. -/
namespace Talmud.NoDecreeWithoutConfusion
open Catalog

def paragraph18 : List String := ["ורבי", "אליעזר", "בשלמא", "התם", "(ויקרא", "טו,", "לב)", "לטמאה", "בה", "אמר", "רחמנא", "שאינה", "סותרת", "אלא", "יומה", "ואי", "משום", "איחלופי", "זב", "בבעל", "קרי", "לא", "מיחלף"]
def paragraph19 : List String := ["נזיר", "שהילך", "על", "גבי", "סככות", "ופרעות", "נמי", "מדאורייתא", "אהל", "מעליא", "בעינן", "ורבנן", "הוא", "דגזור", "ורבנן", "בדאורייתא", "לא", "מיחלף"]
def paragraph20 : List String := ["אבל", "הכא", "אי", "חיישינן", "דלמא", "חזאי", "בספק", "אתי", "לאיחלופי", "בודאי"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev decree (similar sameAuthority : Bool) : Bool := similar && sameAuthority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 3 = ["ורבי", "אליעזר", "בשלמא"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 8 = ["ואי", "משום", "איחלופי", "זב", "בבעל", "קרי", "לא", "מיחלף"]) ∧
    (decree false a = false ∧ decree s false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 45).take 6 = ["דלמא", "חזאי", "בספק", "אתי", "לאיחלופי", "בודאי"]) ∧
    (decree true true = true ∧ decree false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoDecreeWithoutConfusion
