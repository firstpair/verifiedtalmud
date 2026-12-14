import VerifiedTalmud.Catalog
/-! 122b:8–10. The first flag treats the case like a capital case, the second asks what Torah law requires. By Torah law both kinds of case require inquiry and interrogation. The Sages waived inquiry in monetary cases so as not to lock the door before borrowers. One side treats the testimony as monetary because of the marriage contract; the other as capital because it permits a married woman. -/
namespace Talmud.InquiryInMonetaryAndCapitalCases
open Catalog

def paragraph8 : List String := ["וקמיפלגי", "בדר'", "חנינא", "דאמר", "רבי", "חנינא", "דבר", "תורה", "אחד", "דיני", "ממונות", "ואחד", "דיני", "נפשות", "בדרישה", "וחקירה", "שנאמר", "(ויקרא", "כד,", "כב)", "משפט", "אחד", "יהיה", "לכם"]
def paragraph9 : List String := ["ומה", "טעם", "אמרו", "דיני", "ממונות", "אין", "צריכין", "דרישה", "וחקירה", "שלא", "תנעול", "דלת", "בפני", "לוין"]
def paragraph10 : List String := ["ובמאי", "קמיפלגי", "מר", "סבר", "כיון", "דאיכא", "כתובה", "למשקל", "כדיני", "ממונות", "דמי", "ומר", "סבר", "כיון", "דקא", "שרינן", "אשת", "איש", "לעלמא", "כדיני", "נפשות", "דמי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev needsInquiry (likeCapital byTorahLaw : Bool) : Bool := likeCapital || byTorahLaw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 4 = ["דאמר", "רבי", "חנינא", "דבר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 10 = ["דבר", "תורה", "אחד", "דיני", "ממונות", "ואחד", "דיני", "נפשות", "בדרישה", "וחקירה"]) ∧
    (needsInquiry false true = true ∧ needsInquiry true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 42).take 7 = ["כיון", "דאיכא", "כתובה", "למשקל", "כדיני", "ממונות", "דמי"]) ∧
    (needsInquiry false false = false ∧ needsInquiry true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InquiryInMonetaryAndCapitalCases
