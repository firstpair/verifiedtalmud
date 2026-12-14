import VerifiedTalmud.Catalog
/-! 9b:8. The first flag marks the view that the evening prayer is obligatory, the second that he has loosened his belt. On the view that it is voluntary he is left alone once the belt is loosened; on the view that it is obligatory he is troubled. The afternoon prayer is obligatory for everyone, so by this rule he should be troubled to stop, yet the mishna says that those who began do not stop. -/
namespace Talmud.BabylonianScholarsLoosenedBelts
open Catalog

def words : List String := ["אמר", "אביי", "הני", "חברין", "בבלאי", "למאן", "דאמר", "תפלת", "ערבית", "רשות", "כיון", "דשרא", "ליה", "המייניה", "לא", "מטרחינן", "ליה", "ולמ\"ד", "חובה", "מטרחינן", "ליה", "והא", "תפלת", "מנחה", "דלכולי", "עלמא", "חובה", "היא", "ותנן", "אם", "התחילו", "אין", "מפסיקין", "ואמר", "רבי", "חנינא", "משיתיר", "חגורו"]

abbrev interruptMeal (eveningObligatory loosenedBelt : Bool) := eveningObligatory || !loosenedBelt

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "הני"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 10).take 7 = ["כיון", "דשרא", "ליה", "המייניה", "לא", "מטרחינן", "ליה"]) ∧
    (interruptMeal false true = false ∧ interruptMeal true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 7 = ["והא", "תפלת", "מנחה", "דלכולי", "עלמא", "חובה", "היא"]) ∧
    (interruptMeal true true = true ∧ interruptMeal false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabylonianScholarsLoosenedBelts
