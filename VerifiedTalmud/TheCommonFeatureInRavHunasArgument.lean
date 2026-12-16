import VerifiedTalmud.Catalog
/-! 5b:1–5. The document counters the objection based on substantial enjoyment. A feature of only the first two methods is not common to all three. He limits the money comparison to marriage. The lack of that feature for money defeats the proposed common objection regardless of the other methods. -/
namespace Talmud.TheCommonFeatureInRavHunasArgument
open Catalog

def paragraph1 : List String := ["חופה", "שגומרת", "אינו", "דין", "שתקנה", "מה", "לכסף", "שכן", "פודין", "בו", "הקדשות", "ומעשר", "שני", "ביאה", "תוכיח"]
def paragraph2 : List String := ["מה", "לביאה", "שכן", "קונה", "ביבמה", "כסף", "יוכיח", "וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שקונין", "בעלמא", "וקונין", "כאן", "אף", "אני", "אביא", "חופה", "שקונה", "בעלמא", "וקונה", "כאן"]
def paragraph3 : List String := ["מה", "לצד", "השוה", "שבהן", "שכן", "הנאתן", "מרובה", "שטר", "יוכיח", "מה", "לשטר", "שכן", "מוציא", "בבת", "ישראל", "כסף", "וביאה", "יוכיחו"]
def paragraph4 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שקונין", "בעלמא", "וקונין", "כאן", "אף", "אני", "אביא", "חופה", "שקונה", "בעלמא", "וקונה", "כאן"]
def paragraph5 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "ישנן", "בע\"כ", "ורב", "הונא", "כסף", "מיהא", "באישות", "לא", "אשכחן", "בע\"כ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev common277 (money relations document : Bool) := money && relations && document

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 101).take 2 = ["ורב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 53).take 5 = ["שכן", "הנאתן", "מרובה", "שטר", "יוכיח"]) ∧
    (common277 true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r d : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 94).take 15 = ["מה", "להצד", "השוה", "שבהן", "שכן", "ישנן", "בע\"כ", "ורב", "הונא", "כסף", "מיהא", "באישות", "לא", "אשכחן", "בע\"כ"]) ∧
    (common277 false r d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.TheCommonFeatureInRavHunasArgument
