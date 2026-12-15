import VerifiedTalmud.Catalog
/-! 5b:10–13. Hold the man’s payment fixed. The negative clause read exclusively rules out only the woman both giving and speaking. Use none for the doubt requiring rabbinic caution. Both accounts recognize his declaration with his payment. -/
namespace Talmud.ConflictingInferencesOnBetrothalSpeech
open Catalog

def paragraph10 : List String := ["ת\"ר", "כיצד", "בכסף", "נתן", "לה", "כסף", "או", "שוה", "כסף", "ואמר", "לה", "הרי", "את", "מקודשת", "לי", "הרי", "את", "מאורסת", "לי", "הרי", "את", "לי", "לאינתו", "הרי", "זו", "מקודשת", "אבל", "היא", "שנתנה", "ואמרה", "היא", "הריני", "מקודשת", "לך", "הריני", "מאורסת", "לך", "הריני", "לך", "לאינתו", "אינה", "מקודשת"]
def paragraph11 : List String := ["מתקיף", "לה", "רב", "פפא", "טעמא", "דנתן", "הוא", "ואמר", "הוא", "הא", "נתן", "הוא", "ואמרה", "היא", "אינה", "מקודשת", "אימא", "סיפא", "אבל", "היא", "שנתנה", "לו", "ואמרה", "היא", "לא", "הוו", "קידושין", "טעמא", "דנתנה", "היא", "ואמרה", "היא", "הא", "נתן", "הוא", "ואמרה", "היא", "הוו", "קידושין"]
def paragraph12 : List String := ["רישא", "דוקא", "סיפא", "כדי", "נסבה", "ותני", "סיפא", "מילתא", "דסתרא", "לה", "לרישא"]
def paragraph13 : List String := ["אלא", "ה\"ק", "נתן", "הוא", "ואמר", "הוא", "פשיטא", "דהוו", "קידושין", "נתן", "הוא", "ואמרה", "היא", "נעשה", "כמי", "שנתנה", "היא", "ואמרה", "היא", "ולא", "הוו", "קידושין", "ואב\"א", "נתן", "הוא", "ואמר", "הוא", "מקודשת", "נתנה", "היא", "ואמרה", "היא", "אינה", "מקודשת", "נתן", "הוא", "ואמרה", "היא", "ספיקא", "היא", "וחיישינן", "מדרבנן:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev opening (heGives heSpeaks : Bool) := heGives && heSpeaks
abbrev closing (heGives heSpeaks : Bool) := heGives || heSpeaks
abbrev reading (doubt heSpeaks : Bool) : Option Bool := if heSpeaks then some true else if doubt then none else some false

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 44).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 6 = ["נתן", "לה", "כסף", "או", "שוה", "כסף"] ∧
     (words.drop 42).take 4 = ["מתקיף", "לה", "רב", "פפא"] ∧
     (words.drop 74).take 7 = ["הא", "נתן", "הוא", "ואמרה", "היא", "הוו", "קידושין"]) ∧
    (opening true s ≠ closing true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 101).take 13 = ["נתן", "הוא", "ואמרה", "היא", "נעשה", "כמי", "שנתנה", "היא", "ואמרה", "היא", "ולא", "הוו", "קידושין"] ∧
     (words.drop 126).take 8 = ["נתן", "הוא", "ואמרה", "היא", "ספיקא", "היא", "וחיישינן", "מדרבנן:"]) ∧
    (reading false false = some false ∧ reading true false = none ∧ reading false true = reading true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConflictingInferencesOnBetrothalSpeech
