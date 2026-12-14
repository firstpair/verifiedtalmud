import VerifiedTalmud.Catalog
/-! 26a:8–9. A true flag marks an offering that atones for sin. Yom Kippur atones for sins and not for impurities, as Rav Hoshaya reads the verse. Her offering comes to permit her to eat sacrificial food, so it does not count as atoning. -/
namespace Talmud.DoubtfulBirthAfterYomKippur
open Catalog

def paragraph8 : List String := ["ספק", "יולדת", "שעבר", "עליה", "יוה\"כ", "לא", "תייתי", "דהא", "כפר", "עליה", "יוה\"כ", "דחטא", "שאין", "מכיר", "בו", "אלא", "המקום", "הוא", "אמר", "רב", "הושעיא", "(ויקרא", "טז,", "טז)", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]
def paragraph9 : List String := ["ולר'", "שמעון", "בן", "יוחי", "דאמר", "יולדת", "חוטאת", "היא", "מאי", "איכא", "למימר", "יולדת", "כי", "קא", "מייתי", "קרבן", "לאישתרויי", "באכילת", "קדשים", "הוא", "ולא", "לכפרה", "מתיא"]

def words : List String := paragraph8 ++ paragraph9
abbrev forAtonement (permitsEating : Bool) := !permitsEating
abbrev stillBrings (atoningOffering : Bool) := !atoningOffering

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 30).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 5 = ["לכל", "חטאתם", "ולא", "לכל", "טומאתם"]) ∧
    (stillBrings s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 6 = ["לאישתרויי", "באכילת", "קדשים", "הוא", "ולא", "לכפרה"]) ∧
    (stillBrings (forAtonement true) = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DoubtfulBirthAfterYomKippur
