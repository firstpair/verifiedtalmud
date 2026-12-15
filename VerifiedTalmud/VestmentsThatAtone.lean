import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 88b:5–8. The flags mark that offerings atone and that the two passages are juxtaposed. Rabbi Inini bar Sason, entered under the catalog’s spelling Anani bar Sason: as offerings atone, so do the vestments. The flags mark that the sin is malicious and that it was spoken. Rabbi Ḥanina (bar Ḥama, the plain Bavli name): the robe with its sounding bells atones for evil sound. -/
namespace Talmud.VestmentsThatAtone
open Catalog

def paragraph5 : List String := ["ואמר", "רבי", "עיניני", "בר", "ששון", "למה", "נסמכה", "פרשת", "קרבנות", "לפרשת", "בגדי", "כהונה", "לומר", "לך", "מה", "קרבנות", "מכפרין", "אף", "בגדי", "כהונה", "מכפרין"]
def paragraph6 : List String := ["כתונת", "מכפרת", "על", "שפיכות", "דם", "שנאמר", "(בראשית", "לז,", "לא)", "וישחטו", "שעיר", "עזים", "ויטבלו", "את", "הכתנת", "בדם", "מכנסים", "מכפרת", "על", "גילוי", "עריות", "שנאמר", "(שמות", "כח,", "מב)", "ועשה", "להם", "מכנסי", "בד", "[לכסות", "(את)", "בשר", "ערוה]", "מצנפת", "מכפרת", "על", "גסי", "הרוח", "מנין", "אמר", "רבי", "חנינא", "יבא", "דבר", "שבגובה", "ויכפר", "על", "גובה"]
def paragraph7 : List String := ["אבנט", "מכפר", "על", "הרהור", "הלב", "'", "היכא", "דאיתיה", "חושן", "מכפר", "על", "הדינין", "שנא'", "(שמות", "כח,", "טו)", "ועשית", "חושן", "משפט", "אפוד", "מכפר", "על", "עבודת", "כוכבים", "שנאמר", "(הושע", "ג,", "ד)", "אין", "אפוד", "ותרפים"]
def paragraph8 : List String := ["מעיל", "מכפר", "על", "לשון", "הרע", "מנין", "א\"ר", "חנינא", "יבא", "דבר", "שבקול", "ויכפר", "על", "קול", "הרע", "וציץ", "מכפר", "על", "עזות", "פנים", "בציץ", "כתיב", "(שמות", "כח,", "לח)", "והיה", "על", "מצח", "אהרן", "ובעזות", "פנים", "כתיב", "(ירמיהו", "ג,", "ג)", "ומצח", "אשה", "זונה", "היה", "לך"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev atones (offeringsAtone juxtaposed : Bool) : Bool := offeringsAtone && juxtaposed
abbrev robeAtonesFor (malicious spoken : Bool) : Bool := malicious && spoken

def inPassage (p : Person) : Bool :=
  if p = «rabbi-anani-b-sason» then decide ((words.drop 2).take 3 = ["עיניני", "בר", "ששון"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 62).take 1 = ["חנינא"]) else
  false

theorem textualCase (o j : Bool) :
    (inPassage «rabbi-anani-b-sason» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 14).take 7 = ["מה", "קרבנות", "מכפרין", "אף", "בגדי", "כהונה", "מכפרין"]) ∧
    (atones o j = true ↔ o = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases j <;> decide

theorem consequence (m s : Bool) :
    (inPassage «rabbi-anani-b-sason» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 108).take 7 = ["יבא", "דבר", "שבקול", "ויכפר", "על", "קול", "הרע"]) ∧
    (robeAtonesFor m s = true → s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.VestmentsThatAtone
