import VerifiedTalmud.Catalog
/-! 15a:13–16. Measure the gap between stones in handbreadths. Rabbi Hiyya’s baraita: the flags say whether the recess is visible from outside or from inside. -/
namespace Talmud.StonesThatProtrude
open Catalog

def paragraph13 : List String := ["ת\"ש", "אבני", "גדר", "היוצאות", "מן", "הגדר", "מובדלות", "זו", "מזו", "פחות", "משלשה", "אין", "צריך", "לחי", "אחר", "שלשה", "צריך", "לחי", "אחר"]
def paragraph14 : List String := ["הכא", "נמי", "שבנאן", "מתחילה", "לכך", "אי", "הכי", "פשיטא", "מהו", "דתימא", "למיסר", "בניינא", "הוא", "דעבידא", "קמ\"ל"]
def paragraph15 : List String := ["ת\"ש", "דתני", "ר'", "חייא", "כותל", "שצידו", "אחד", "כנוס", "מחברו", "בין", "שנראה", "מבחוץ", "ושוה", "מבפנים", "ובין", "שנראה", "מבפנים", "ושוה", "מבחוץ", "נדון", "משום", "לחי"]
def paragraph16 : List String := ["הכא", "נמי", "שעשאו", "מתחילה", "לכך", "אי", "הכי", "מאי", "קמ\"ל", "הא", "קמ\"ל", "נראה", "מבחוץ", "ושוה", "מבפנים", "נדון", "משום", "לחי"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev needsPost2224 (gap : Nat) : Bool := decide (3 ≤ gap)
abbrev counts2224 (outside inside : Bool) := outside || inside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 37).take 1 = ["חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 9).take 10 = ["פחות", "משלשה", "אין", "צריך", "לחי", "אחר", "שלשה", "צריך", "לחי", "אחר"]) ∧
    (needsPost2224 2 = false ∧ needsPost2224 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o i : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 43).take 13 = ["בין", "שנראה", "מבחוץ", "ושוה", "מבפנים", "ובין", "שנראה", "מבפנים", "ושוה", "מבחוץ", "נדון", "משום", "לחי"]) ∧
    (counts2224 o i = true ↔ o = true ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases i <;> decide

end Talmud.StonesThatProtrude
