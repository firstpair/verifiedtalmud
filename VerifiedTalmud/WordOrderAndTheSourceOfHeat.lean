import VerifiedTalmud.Catalog
/-! 75a:17, 75a:20. Read the expansion as including derivative heat only where it proceeds from fire. A hot material with neither direct fire nor that origin remains outside the expansion. In the exchange of Rabbi Yirmeya and Rabbi Zeira, a later verb can expand the fire clause only if available. Here the later expression covers the ash site even without ashes. Isolate the effect of assigning that verb a separate task. -/
namespace Talmud.WordOrderAndTheSourceOfHeat
open Catalog

def paragraph17 : List String := ["ואלא", "באש", "ל\"ל", "לאפוקי", "אבר", "מעיקרו"]
def paragraph20 : List String := ["התם", "נמי", "כתיבא", "שריפה", "לבסוף", "דכתיב"]
def context75ap13 : List String := ["שאני", "התם", "דאמר", "קרא", "באש", "תשרף", "תשרף", "לרבות", "כל", "שריפות", "הבאות", "מן", "האש"]
def context75ap18 : List String := ["אמר", "ליה", "רבי", "ירמיה", "לרבי", "זירא", "וכל", "היכא", "דכתיב", "באש", "תשרף", "לרבות", "כל", "שריפות", "הבאות", "מחמת", "אש", "הוא", "והא", "גבי", "פרים", "הנשרפים", "דכתיב", "בהו", "(ויקרא", "ד,", "יב)", "ושרף", "אותו", "על", "עצים", "באש", "ותניא", "באש", "ולא", "בסיד", "רותח", "ולא", "בגפסיס", "רותח"]
def context75ap19 : List String := ["א\"ל", "הכי", "השתא", "התם", "כתיב", "באש", "והדר", "תשרף", "לרבות", "כל", "שריפות", "הבאות", "מחמת", "האש", "הכא", "כתיב", "ושרף", "אותו", "על", "עצים", "באש", "לבסוף", "אש", "למימרא", "דאש", "אין", "מידי", "אחרינא", "לא"]
def context75bp1 : List String := ["(ויקרא", "ד,", "יב)", "על", "שפך", "הדשן", "ישרף", "אמרי", "ההוא", "ישרף", "מיבעי", "ליה", "לכדתניא", "ישרף", "אע\"פ", "שאין", "שם", "דשן", "ישרף", "אע\"פ", "שהצית", "האור", "ברובו"]
def words : List String := paragraph17 ++ paragraph20

def included (direct derivative : Bool) := direct || derivative
def extended (finalVerb free direct derivative : Bool) :=
  direct || (finalVerb && free && derivative)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context75ap18.drop 2).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((context75ap18.drop 4).take 2 = ["לרבי", "זירא"]) else
  false

theorem remainingRestriction (d r : Bool) :
    ((context75ap13.drop 6).take 7 = ["תשרף", "לרבות", "כל", "שריפות", "הבאות", "מן", "האש"] ∧
     (words.drop 3).take 3 = ["לאפוקי", "אבר", "מעיקרו"]) ∧
    (included d r = false ↔ d = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem laterVerb (d r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (context75ap19.drop 21).take 8 = ["לבסוף", "אש", "למימרא", "דאש", "אין", "מידי", "אחרינא", "לא"] ∧
     (context75bp1.drop 13).take 5 = ["ישרף", "אע\"פ", "שאין", "שם", "דשן"] ∧
     (words.drop 6).take 5 = ["התם", "נמי", "כתיבא", "שריפה", "לבסוף"]) ∧
    (extended true true d r ≠ extended true false d r ↔ d = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.WordOrderAndTheSourceOfHeat
