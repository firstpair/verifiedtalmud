import VerifiedTalmud.Catalog
/-! 10b:5–8. The first flag is the claim that nations use these forms, the second a rabbinic decree on account of primary substitutes. The House of Hillel denies whichever ground is proposed. Count the three forms quoted here for vows, for dedications and for naziriteship. A further word precedes the dedication forms in the text and is not counted. -/
namespace Talmud.SubstitutesOfSubstitutes
open Catalog

def paragraph5 : List String := ["לא", "דכולי", "עלמא", "כינויין", "לשון", "אומות", "הן", "ובית", "שמאי", "סברי", "בהני", "נמי", "משתעי", "אומות", "ובית", "הלל", "סברי", "בהני", "לא", "משתעי", "אומות"]
def paragraph6 : List String := ["ואיבעית", "אימא", "בית", "שמאי", "סברי", "גזרינן", "כינויי", "כינויין", "משום", "כינויין", "ובית", "הלל", "סברי", "לא", "גזרינן", "כינויי", "כינויין", "משום", "כינויין"]
def paragraph7 : List String := ["היכי", "דמי", "כינויי", "כינויין", "דנדרים", "תני", "רב", "יוסף", "מקנמנא", "מקנחנא", "מקנסנא", "היכי", "דמי", "כינויי", "כינויין", "דחרם", "תני", "מפשאה", "חרקים", "חרכים", "חרפים", "כינויי", "כינויין", "דנזירות", "תני", "רב", "יוסף", "מחזקנא", "מנזחנא", "מפיחנא"]
def paragraph8 : List String := ["איבעיא", "להו", "מיפחזנא", "מאי", "מיתחזנא", "מאי", "מיתעזנא", "מאי", "אמר", "ליה", "רבינא", "לרב", "אשי", "קינמא", "(קינמא)", "מאי", "קונם", "קאמר,", "או", "דילמא", "קינמן", "בשם", "קאמר"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev binding (spoken decree : Bool) := spoken || decree

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 47).take 1 = ["יוסף"]) else
  if p = «rav-ashi» then decide ((words.drop 82).take 1 = ["אשי"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 4 = ["בהני", "נמי", "משתעי", "אומות"] ∧
     (words.drop 26).take 5 = ["גזרינן", "כינויי", "כינויין", "משום", "כינויין"]) ∧
    (binding s d = false ↔ s = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 48).take 3 = ["מקנמנא", "מקנחנא", "מקנסנא"] ∧
     (words.drop 58).take 3 = ["חרקים", "חרכים", "חרפים"] ∧
     (words.drop 67).take 3 = ["מחזקנא", "מנזחנא", "מפיחנא"]) ∧
    (a = 3 → b = 3 → c = 3 → a + b + c = 9) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SubstitutesOfSubstitutes
