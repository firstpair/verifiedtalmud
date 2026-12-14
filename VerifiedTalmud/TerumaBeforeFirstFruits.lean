import VerifiedTalmud.Catalog
/-! 4a:3–4. The first flag marks separating teruma before first fruits. The second selects the view that this is punished by lashes. Both speak of the reversed order and differ only on the lashes. His colleague is abbreviated in the text and not modeled. -/
namespace Talmud.TerumaBeforeFirstFruits
open Catalog

def paragraph3 : List String := ["משום", "רבי", "יוסי", "בר'", "חנינא", "אמרו", "אף", "המקדים", "תרומה", "לביכורים", "מאי", "טעמא", "דרבי", "יוסי", "ברבי", "חנינא", "אמר", "קרא", "(שמות", "כב,", "כח)", "מלאתך", "ודמעך", "לא", "תאחר", "מלאה", "אלו", "ביכורים", "ודמעך", "אלו", "תרומה", "ואמרה", "לא", "תאחר"]
def paragraph4 : List String := ["איתמר", "הקדים", "תרומה", "לביכורים", "ר\"א", "ור'", "יוסי", "ברבי", "חנינא", "חד", "אמר", "לוקה", "וחד", "אמר", "אינו", "לוקה", "תסתיים", "דר'", "יוסי", "בר'", "חנינא", "הוא", "דאמר", "לוקה", "מדאמר", "ר'", "יוסי", "בר'", "חנינא", "אף", "המקדים", "תרומה", "לביכורים", "(לוקה)"]

def words : List String := paragraph3 ++ paragraph4
abbrev lashed (reversedOrder strictView : Bool) := reversedOrder && strictView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 12).take 4 = ["דרבי", "יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 25).take 6 = ["מלאה", "אלו", "ביכורים", "ודמעך", "אלו", "תרומה"]) ∧
    (lashed v true = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 43).take 7 = ["חד", "אמר", "לוקה", "וחד", "אמר", "אינו", "לוקה"]) ∧
    (lashed true y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TerumaBeforeFirstFruits
