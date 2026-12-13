import VerifiedTalmud.Catalog
/-! 5a:5. The ark has height nine in handbreadths. The missing cover height must be one to give a combined ten. The calculation is conditional on that total. With the ark fixed, no two distinct choices for the unspecified height can yield the same total. The stated length and breadth supply no value for it in this calculation. -/
namespace Talmud.HaninaAndTheMissingDimensionOfTheCover
open Catalog

def words : List String := ["בשלמא", "ארון", "תשעה", "דכתיב", "(שמות", "כה,", "י)", "ועשו", "ארון", "עצי", "שטים", "אמתים", "וחצי", "ארכו", "ואמה", "וחצי", "רחבו", "ואמה", "וחצי", "קומתו", "אלא", "כפורת", "טפח", "מנלן", "דתני", "רבי", "חנינא", "כל", "הכלים", "שעשה", "משה", "נתנה", "בהן", "תורה", "מדת", "ארכן", "ומדת", "רחבן", "ומדת", "קומתן", "כפורת", "מדת", "ארכה", "ומדת", "רחבה", "נתנה", "מדת", "קומתה", "לא", "נתנה"]

def combined (coverHeight : Nat) := 9 + coverHeight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 26).take 1 = ["חנינא"]) else
  if p = «moses» then decide ((words.drop 30).take 1 = ["משה"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «moses» = true ∧
     (words.drop 1).take 2 = ["ארון", "תשעה"] ∧
     (words.drop 20).take 4 = ["אלא", "כפורת", "טפח", "מנלן"] ∧
     (words.drop 46).take 4 = ["מדת", "קומתה", "לא", "נתנה"]) ∧
    (combined h = 10 ↔ h = 1) := by
  refine ⟨by decide, ?_⟩
  unfold combined
  omega

theorem consequence (h k : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «moses» = true ∧
     (words.drop 41).take 5 = ["מדת", "ארכה", "ומדת", "רחבה", "נתנה"] ∧
     (words.drop 46).take 4 = ["מדת", "קומתה", "לא", "נתנה"]) ∧
    (combined h = combined k ↔ h = k) := by
  refine ⟨by decide, ?_⟩
  unfold combined
  omega

end Talmud.HaninaAndTheMissingDimensionOfTheCover
