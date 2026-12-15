import VerifiedTalmud.Catalog
/-! 85a:15–18. Record purity and permission to eat in that order. Vary whether crossing between groups invalidates the meat. Use an explicit negative decision for the Paschal offering and no decision for other sacred meat. -/
namespace Talmud.PurityAndRemovalBetweenPaschalGroups
open Catalog

def paragraph15 : List String := ["ת\"ש", "המוציא", "בשר", "פסח", "מחבורה", "לחבורה", "אע\"פ", "שהוא", "בלא", "תעשה", "טהור", "מאי", "לאו", "טהור", "ואסור", "דיוצא", "מחבורה", "לחבורה", "כיוצא", "חוץ", "למחיצתו", "דמי", "ומפסיל", "ואפי'", "הכי", "קתני", "טהור", "אלמא", "לא", "גזרו", "רבנן", "טומאה"]
def paragraph16 : List String := ["לא", "טהור", "ומותר", "דיוצא", "מחבורה", "לחבורה", "לאו", "כיוצא", "חוץ", "למחיצתו", "דמי", "ולא", "מפסיל"]
def paragraph17 : List String := ["והא", "קא", "תני", "סיפא", "האוכלו", "הרי", "זה", "בל\"ת", "בשלמא", "למאן", "דאמר", "כביצה", "דאית", "ביה", "כזית", "ולית", "ביה", "כביצה", "אלא", "למאן", "דאמר", "כזית", "מאי", "איכא", "למימר"]
def paragraph18 : List String := ["אלא", "ביוצא", "בפסח", "לא", "מיבעיא", "לן", "דלא", "גזרו", "רבנן", "טומאה", "מאי", "טעמא", "בני", "חבורה", "זריזין", "הן", "ומזהר", "זהירי", "ביה", "אלא", "כי", "קמיבעיא", "לן", "ביוצא", "בקדשים", "מאי", "תיקו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev readings (invalid : Bool) := (true, !invalid)
abbrev decree (paschal : Bool) : Option Bool := if paschal then some false else none

theorem textualCase (i : Bool) :
    ((words.drop 11).take 4 = ["מאי", "לאו", "טהור", "ואסור"] ∧
     (words.drop 32).take 3 = ["לא", "טהור", "ומותר"]) ∧
    ((readings i).1 = (readings (!i)).1 ∧ (readings i).2 ≠ (readings (!i)).2) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    ((words.drop 71).take 9 = ["ביוצא", "בפסח", "לא", "מיבעיא", "לן", "דלא", "גזרו", "רבנן", "טומאה"] ∧
     (words.drop 82).take 4 = ["בני", "חבורה", "זריזין", "הן"] ∧
     (words.drop 93).take 4 = ["ביוצא", "בקדשים", "מאי", "תיקו"]) ∧
    (decree true = some false ∧ decree false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurityAndRemovalBetweenPaschalGroups
