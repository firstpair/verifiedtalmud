import VerifiedTalmud.Catalog
import VerifiedTalmud.OrderOfExamplesInNazir
/-! 2b:1–2, 2b:4–5, 2b:6–8, 2b:9–10, 2b:11–12, 2b:13–14. Begin with vows alone, then the juxtaposition with oaths, then the decision to include all four kinds. The order of the four has its own explanation in the following line. Reuse the ordering convention from Nazir 2a. With substitutes true and incomplete declarations false, only the expanded heading can explain the observed first example by reversal. Lights, insulation and clothing each have permission followed by prohibition. With permission coded true, reversal predicts the actual prohibitive example first in all three. Mark the heading actually explained first as true. In these multi-part lists that heading is also the opening one. A last-heading rule fails when the last is marked false. Treat the opening class as true, the last as false, and vary the interior class. The first versus last distinction survives every assignment to the middle. The animal question has two headings, like the lighting question. Yet it explains the first, permitted class first. A deterministic rule based solely on the number of headings cannot return both results. -/
namespace Talmud.ParallelOpeningsInVowsAndNazir
open Catalog

def paragraph1 : List String := ["גמ׳", "כל", "כינויי", "נדרים", "כנדרים", "מאי", "שנא", "גבי", "נזיר", "דלא", "קתני", "להו", "לכולהו", "ומאי", "שנא", "גבי", "נדרים", "דקתני", "לכולהו"]
def paragraph2 : List String := ["משום", "דנדר", "ושבועה", "כתיבי", "גבי", "הדדי", "תני", "תרתין", "וכיון", "דתני", "תרתין", "תני", "לכולהו"]
def paragraph4 : List String := ["פתח", "בכינויין", "כל", "כנויי", "נדרים", "ומפרש", "ידות", "האומר", "לחבירו", "מודר", "אני", "ממך", "ותו", "ידות", "אינשי"]
def paragraph5 : List String := ["איירי", "בהון", "וחסורי", "מיחסרא", "והכי", "קתני", "כל", "כינויי", "נדרים", "כנדרים", "וידות", "נדרים", "כנדרים"]
def paragraph6 : List String := ["וליפרוש", "כינויין", "ברישא"]
def paragraph7 : List String := ["ההוא", "דסליק", "מיניה", "ההוא", "מפרש", "ברישא", "כדתנן", "במה", "מדליקין", "ובמה", "אין", "מדליקין", "אין", "מדליקין", "כו'"]
def paragraph8 : List String := ["במה", "טומנין", "ובמה", "אין", "טומנין", "אין", "טומנין", "כו'", "במה", "אשה", "יוצאה", "ובמה", "אינה", "יוצאה", "לא", "תצא", "אשה"]
def paragraph9 : List String := ["וכל", "היכא", "דפתח", "לא", "מפרש", "ברישא", "והתנן", "יש", "נוחלין", "ומנחילין", "נוחלין", "ולא", "מנחילין", "ואלו", "נוחלין", "ומנחילין"]
def paragraph10 : List String := ["יש", "מותרות", "לבעליהן", "ואסורות", "ליבמיהן", "מותרות", "ליבמיהן", "ואסורות", "לבעליהן", "ואלו", "מותרות", "לבעליהן", "ואסורות", "ליבמיהן"]
def paragraph11 : List String := ["יש", "טעונות", "שמן", "ולבונה", "שמן", "ולא", "לבונה", "ואלו", "טעונות", "שמן", "ולבונה", "יש", "טעונות", "הגשה", "ואין", "טעונות", "תנופה", "תנופה", "ולא", "הגשה", "ואלו", "טעונות", "הגשה"]
def paragraph12 : List String := ["יש", "בכור", "לנחלה", "ואין", "בכור", "לכהן", "בכור", "לכהן", "ואין", "בכור", "לנחלה", "ואיזהו", "בכור", "לנחלה", "ואין", "בכור", "לכהן"]
def paragraph13 : List String := ["הלין", "משום", "דאוושו", "ליה", "מפרש", "ההוא", "דפתח", "ברישא"]
def paragraph14 : List String := ["והא", "במה", "בהמה", "יוצאה", "ובמה", "אינה", "יוצאה", "דלא", "אוושא", "וקתני", "יוצא", "גמל"]
def context2bp3 : List String := ["וליתני", "כינוי", "שבועות", "בתר", "נדרים", "איידי", "דתנא", "נדרים", "דמיתסר", "חפצא", "עליה", "תנא", "נמי", "חרמים", "דמיתסר", "חפצא", "עליה", "לאפוקי", "שבועה", "דקאסר", "נפשיה", "מן", "חפצא"]
def context2ap3 : List String := ["האומר", "לחברו", "מודרני", "ממך", "מופרשני", "ממך", "מרוחקני", "ממך", "שאני", "אוכל", "לך", "שאני", "טועם", "לך", "אסור"]
def context3ap1 : List String := ["אלא", "לאו", "דווקא", "זימנין", "מפרש", "ההוא", "דפתח", "ברישא", "זימנין", "ההוא", "דסליק", "מפרש", "ברישא", "ואיבעית", "אימא", "ידות", "איידי", "דאתיין", "מדרשא", "מפרש", "להון", "ברישא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

open OrderOfExamplesInNazir
def proposed (many : Bool) (xs : List Bool) := if many then xs.head? else (lastFirst xs).head?
def lineup (pair completeList : Bool) : Nat := if pair then (if completeList then 4 else 2) else 1

theorem inclusion (p e : Bool) :
    ((context2bp3.drop 11).take 6 = ["תנא", "נמי", "חרמים", "דמיתסר", "חפצא", "עליה"] ∧
     (words.drop 5).take 8 = ["מאי", "שנא", "גבי", "נזיר", "דלא", "קתני", "להו", "לכולהו"] ∧
     (words.drop 27).take 5 = ["וכיון", "דתני", "תרתין", "תני", "לכולהו"]) ∧
    (lineup p e = 4 ↔ p = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

theorem restored :
    ((context2ap3.drop 2).take 2 = ["מודרני", "ממך"] ∧
     (words.drop 32).take 2 = ["פתח", "בכינויין"] ∧
     (words.drop 57).take 3 = ["וידות", "נדרים", "כנדרים"]) ∧
    ((lastFirst [true,false]).head? = some false ∧ (lastFirst [true]).head? ≠ some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem precedents :
    ((words.drop 60).take 3 = ["וליפרוש", "כינויין", "ברישא"] ∧
     (words.drop 70).take 5 = ["במה", "מדליקין", "ובמה", "אין", "מדליקין"] ∧
     (words.drop 86).take 6 = ["במה", "אשה", "יוצאה", "ובמה", "אינה", "יוצאה"]) ∧
    (([false,false,false].map (fun m => proposed m [true,false])) = [some false,some false,some false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem counterexamples (m : Bool) :
    ((words.drop 101).take 4 = ["והתנן", "יש", "נוחלין", "ומנחילין"] ∧
     (words.drop 120).take 5 = ["ואלו", "מותרות", "לבעליהן", "ואסורות", "ליבמיהן"]) ∧
    (proposed m [true,false,false,false] = some true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem offerings (x : Bool) :
    ((words.drop 125).take 4 = ["יש", "טעונות", "שמן", "ולבונה"] ∧
     (words.drop 159).take 6 = ["ואיזהו", "בכור", "לנחלה", "ואין", "בכור", "לכהן"]) ∧
    (proposed true [true,x,false] ≠ proposed false [true,x,false]) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem camel :
    ((context3ap1.drop 3).take 5 = ["זימנין", "מפרש", "ההוא", "דפתח", "ברישא"] ∧
     (words.drop 165).take 4 = ["הלין", "משום", "דאוושו", "ליה"] ∧
     (words.drop 173).take 12 = ["והא", "במה", "בהמה", "יוצאה", "ובמה", "אינה", "יוצאה", "דלא", "אוושא", "וקתני", "יוצא", "גמל"]) ∧
    (¬ ∃ f : Nat → Bool, f 2 = true ∧ f 2 = false) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,a,b⟩
  simp [a] at b

end Talmud.ParallelOpeningsInVowsAndNazir
