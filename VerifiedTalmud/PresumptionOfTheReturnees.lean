import VerifiedTalmud.Catalog
/-! 24b:14–16. Rabbi Yosei: they keep their presumption for consecrated food of the outlying areas only. The flags say whether they are presumed priests and whether the food is of the outlying areas. Their presumption was undermined. -/
namespace Talmud.PresumptionOfTheReturnees
open Catalog

def paragraph14 : List String := ["הלכתא", "מאי", "א\"ל", "אנא", "מתניתא", "ידענא", "דתניא", "ר'", "יוסי", "אומר", "גדולה", "חזקה", "שנאמר", "(עזרא", "ב,", "סא)", "ומבני", "הכהנים", "בני", "חביה", "בני", "הקוץ", "בני", "ברזילי", "אשר", "לקח", "מבנות", "ברזילי", "הגלעדי", "אשה", "ויקרא", "על", "שמם", "אלה", "בקשו", "כתבם", "המתיחשים", "ולא", "נמצאו", "ויגאלו", "מן", "הכהונה", "ויאמר", "התרשתא", "להם", "אשר", "לא", "יאכלו", "מקדש", "הקדשים", "עד", "עמוד", "כהן", "לאורים", "ותומים"]
def paragraph15 : List String := ["אמר", "להם", "הרי", "אתם", "בחזקתכם", "במה", "הייתם", "אוכלים", "בגולה", "בקדשי", "הגבול", "אף", "כאן", "בקדשי", "הגבול", "ואי", "סלקא", "דעתך", "מעלין", "מנשיאות", "כפים", "ליוחסין", "הני", "כיון", "דפרסי", "ידייהו", "אתי", "לאסוקינהו"]
def paragraph16 : List String := ["שאני", "הכא", "דריע", "חזקייהו", "דאי", "לא", "תימא", "הכי", "למאן", "דאמר", "מעלין", "מתרומה", "ליוחסין", "כיון", "דאכלי", "בתרומה", "אתי", "לאסוקינהו", "אלא", "לאו", "משום", "דריע", "חזקייהו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev eats2225 (presumed outlying : Bool) := presumed && outlying
abbrev elevated2225 (statusUndermined : Bool) := !statusUndermined

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 60).take 10 = ["במה", "הייתם", "אוכלים", "בגולה", "בקדשי", "הגבול", "אף", "כאן", "בקדשי", "הגבול"]) ∧
    (eats2225 true true = true ∧ eats2225 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 83).take 4 = ["שאני", "הכא", "דריע", "חזקייהו"]) ∧
    (elevated2225 true = false ∧ elevated2225 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresumptionOfTheReturnees
