import VerifiedTalmud.Catalog
/-! 35b:19–21. The first exception is shared. The additional reading also treats the address in the dream passage as sacred. Allowing other enemies removes the need to identify Israel as the target. The first reading thus leaves the dream address to Nebuchadnezzar outside its exception. -/
namespace Talmud.TheAdditionalSacredReadingInDaniel
open Catalog

def paragraph19 : List String := ["כל", "מלכיא", "האמורים", "בדניאל", "חול", "חוץ", "מזה", "שהוא", "קדש", "(דניאל", "ב,", "לז)", "אנת", "מלכא", "[מלך]", "מלכיא", "די", "אלה", "שמיא", "מלכותא", "חסנא", "ותקפא", "ויקרא", "יהב", "לך"]
def paragraph20 : List String := ["וי\"א", "אף", "זה", "קדש", "שנאמר", "(דניאל", "ד,", "טז)", "מרי", "חלמא", "לשנאך", "ופשרה", "לערך", "למאן", "קאמר", "אי", "סלקא", "דעתך", "לנבוכדנצר", "קאמר", "ליה", "שנאותיה", "מאי", "נינהו", "ישראל", "מילט", "קא", "לייט", "להו", "לישראל"]
def paragraph21 : List String := ["ות\"ק", "סבר", "שונאי", "ישראל", "איכא", "שונאי", "עובדי", "כוכבים", "ליכא:"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev sacred105 (additional dream : Bool) := !dream || additional

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 3).take 1 = ["בדניאל"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 43).take 1 = ["לנבוכדנצר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «daniel» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 0).take 9 = ["כל", "מלכיא", "האמורים", "בדניאל", "חול", "חוץ", "מזה", "שהוא", "קדש"] ∧
     (words.drop 25).take 4 = ["וי\"א", "אף", "זה", "קדש"]) ∧
    (sacred105 true d ≠ sacred105 false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «daniel» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 40).take 6 = ["אי", "סלקא", "דעתך", "לנבוכדנצר", "קאמר", "ליה"] ∧
     (words.drop 55).take 9 = ["ות\"ק", "סבר", "שונאי", "ישראל", "איכא", "שונאי", "עובדי", "כוכבים", "ליכא:"]) ∧
    (sacred105 a true = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheAdditionalSacredReadingInDaniel
