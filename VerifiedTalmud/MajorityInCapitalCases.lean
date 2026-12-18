import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69a:12–15. One says the second of the month and the other the third. Ravina cites this example against Rav Huna son of Rav Yehoshua. Most people are liable to err about the extra day of the month, and the majority is followed even in capital cases. Rabbi Yirmeya of Difti adds another Mishnah. -/
namespace Talmud.MajorityInCapitalCases
open Catalog

def paragraph12 : List String := ["אמרוה", "קמיה", "דרב", "הונא", "בריה", "דרב", "יהושע", "אמר", "ליה", "ובדיני", "נפשות", "מי", "אזלינן", "בתר", "רובא", "התורה", "אמרה", "(במדבר", "לה,", "כד)", "ושפטו", "העדה", "והצילו", "העדה", "ואת", "אמרת", "זיל", "בתר", "רובא"]
def paragraph13 : List String := ["אהדרוה", "קמיה", "דרבינא", "א\"ל", "ובדיני", "נפשות", "לא", "אזלינן", "בתר", "רובא", "והתנן", "אחד", "אומר", "בשנים", "בחדש", "ואחד", "אומר", "בג'", "עדותן", "קיימת", "שזה", "יודע", "בעיבורו", "של", "חדש", "וזה", "אינו", "יודע"]
def paragraph14 : List String := ["ואי", "ס\"ד", "לא", "אמרינן", "זיל", "בתר", "רובא", "נימא", "הני", "דוקא", "קא", "מסהדי", "ואכחושי", "הוא", "דקא", "מכחשי", "אהדדי", "אלא", "לאו", "משום", "דאמרינן", "זיל", "בתר", "רובא", "ורובא", "דאינשי", "עבדי", "דטעו", "בעיבורא", "דירחא"]
def paragraph15 : List String := ["אמר", "רבי", "ירמיה", "מדפתי", "אף", "אנן", "נמי", "תנינא", "בת", "שלש", "שנים", "ויום", "אחד", "מתקדשת", "בביאה", "ואם", "בא", "עליה", "יבם", "קנאה", "וחייבין", "עליה", "משום", "אשת", "איש"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev testimonyStands (datesDiffer followMajority : Bool) := !datesDiffer || followMajority

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 3).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 89).take 2 = ["ירמיה", "מדפתי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph13.drop 2).take 1 = ["דרבינא"]) else
  false

theorem textualCase (first second : Nat) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 40).take 4 = ["אחד", "אומר", "בשנים", "בחדש"]) ∧
    (first = 2 → second = 3 → second - first = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 81).take 6 = ["ורובא", "דאינשי", "עבדי", "דטעו", "בעיבורא", "דירחא"]) ∧
    (testimonyStands true m = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MajorityInCapitalCases
