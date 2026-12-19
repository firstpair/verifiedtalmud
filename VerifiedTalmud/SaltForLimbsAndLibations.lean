import VerifiedTalmud.Catalog
/-! 20b:1, 20b:5. Count the six features listed on the preceding side for limbs against the two urged for blood, without weighting them. The count favors extending the salt rule to limbs. The next page substitutes libations in the argument. Distinguish that change of proof from the separate list of exemptions, which includes both wood and wine. -/
namespace Talmud.SaltForLimbsAndLibations
open Catalog

def paragraph1 : List String := ["אדרבה", "דם", "הוה", "ליה", "לרבויי", "שכן", "מתיר", "כמותה", "נפסל", "בשקיעת", "החמה", "כמותה", "הנך", "נפישן"]
def paragraph5 : List String := ["סמי", "מיכן", "עצים", "ואלא", "קרא", "למעוטי", "מאי", "אי", "למעוטי", "דם", "מעל", "מנחתך", "נפקא"]

def words : List String := paragraph1 ++ paragraph5
def context20ap21 : List String := ["אמר", "מר", "מעל", "מנחתך", "ולא", "מעל", "דמך", "ואימא", "מעל", "מנחתך", "ולא", "מעל", "איבריך"]
def context20ap22 : List String := ["מסתברא", "אברים", "הוה", "ליה", "לרבויי", "שכן", "(אשב\"נ", "טמ\"א", "סימן)"]
def context20ap23 : List String := ["אחרים", "באין", "חובה", "לה", "כמותה", "אישים", "כמותה", "בחוץ", "כמותה", "נותר", "כמותה"]
def context20ap24 : List String := ["טומאה", "כמותה", "מעילה", "כמותה"]
def context21ap1 : List String := ["אפיק", "עצים", "ועייל", "נסכים", "דתניא", "אבל", "היין", "והדם", "והעצים", "והקטרת", "אין", "טעונין", "מלח"]
def prefer (commonA commonB : Nat) := decide (commonB < commonA)
def revised := ["יין","דם","עצים","קטרת"]

theorem countParallels  :
    ((words.drop 5).take 9 = ["שכן", "מתיר", "כמותה", "נפסל", "בשקיעת", "החמה", "כמותה", "הנך", "נפישן"]) ∧
    (((context20ap21.drop 2).take 5 = ["מעל", "מנחתך", "ולא", "מעל", "דמך"] ∧ (context20ap22.drop 0).take 5 = ["מסתברא", "אברים", "הוה", "ליה", "לרבויי"] ∧ (context20ap23.drop 5).take 6 = ["אישים", "כמותה", "בחוץ", "כמותה", "נותר", "כמותה"] ∧ (context20ap24.drop 0).take 4 = ["טומאה", "כמותה", "מעילה", "כמותה"]) ∧ (prefer 6 2 = true ∧ prefer 2 6 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem differentLists  :
    ((words.drop 14).take 3 = ["סמי", "מיכן", "עצים"]) ∧
    (((context21ap1.drop 0).take 4 = ["אפיק", "עצים", "ועייל", "נסכים"]) ∧ ("עצים" ∈ revised ∧ "יין" ∈ revised ∧ "דם" ∈ revised)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaltForLimbsAndLibations
