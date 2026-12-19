import VerifiedTalmud.Catalog
/-! 38b:16–20. A counterexample to the priority of an established claim requires an ordinary uncertain claim. Treating the document as collected or allowing a special policy for marriage contracts defeats that use. On the proposed rereading, the contract question is set aside. The division concerns property entering and leaving with her, so this premise fails under either account of the document. -/
namespace Talmud.AbayeMarriageDocumentObjection
open Catalog

def paragraph16 : List String := ["והא", "הכא", "דספק", "הוא", "ספק", "זנאי", "ספק", "לא", "זנאי", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי", "אלא", "ש\"מ", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]
def paragraph17 : List String := ["ואביי", "לותביה", "מהא", "דלמא", "כתובת", "אשה", "שאני", "משום", "חינא"]
def paragraph18 : List String := ["ולותביה", "כתובה", "דמתניתין"]
def paragraph19 : List String := ["לא", "פליגי", "ולא", "והא", "קתני", "מתה", "מה", "יעשה", "בכתובתה", "ובנכסים", "הנכנסים", "ויוצאין", "עמה", "ב\"ש", "אומרים", "יחלוקו", "יורשי", "הבעל", "עם", "יורשי", "האב", "וב\"ה", "אומרים", "נכסים", "בחזקתן"]
def paragraph20 : List String := ["הכי", "קאמר", "מתה", "מה", "יעשה", "בכתובתה", "ושבקה", "נכסים", "הנכנסים", "והיוצאים", "עמה", "ב\"ש", "אומרים", "יחלוקו", "יורשי", "הבעל", "עם", "יורשי", "האב", "וב\"ה", "אומרים", "נכסים", "בחזקתן"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
def challengesPriority (asCollected specialPolicy explicitlyDivided : Bool) :=
  !asCollected && !specialPolicy && explicitlyDivided

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 21).take 1 = ["ואביי"]) else
  false

theorem textualCase (collected policy : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["ספק", "זנאי", "ספק", "לא", "זנאי"] ∧
     (words.drop 16).take 5 = ["שטר", "העומד", "לגבות", "כגבוי", "דמי"] ∧
     (words.drop 24).take 6 = ["דלמא", "כתובת", "אשה", "שאני", "משום", "חינא"]) ∧
    (challengesPriority collected policy true = true ↔ collected = false ∧ policy = false) := by
  refine ⟨by decide, ?_⟩
  cases collected <;> cases policy <;> decide

theorem consequence (collected policy : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 30).take 3 = ["ולותביה", "כתובה", "דמתניתין"] ∧
     (words.drop 46).take 3 = ["ב\"ש", "אומרים", "יחלוקו"] ∧
     (words.drop 61).take 4 = ["מה", "יעשה", "בכתובתה", "ושבקה"]) ∧
    (challengesPriority collected policy false = false) := by
  refine ⟨by decide, ?_⟩
  cases collected <;> cases policy <;> decide

end Talmud.AbayeMarriageDocumentObjection
