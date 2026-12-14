import VerifiedTalmud.Catalog
/-! 40b:7–9. The first flag marks wine from a storehouse or storeroom; the second marks wine sold from a basket in the market, which may be mixed with grape wine. The wine had been kept in a gentile’s store, so it falls under the permitted case of the baraita. -/
namespace Talmud.AppleWineFromTheStorehouse
open Catalog

def paragraph7 : List String := ["החגבין", "הבאין", "כו':", "ת\"ר", "החגבין", "והקפריסין", "והקפלוטות", "הבאין", "מן", "האוצר", "ומן", "ההפתק", "ומן", "הספינה", "מותרין", "הנמכרין", "בקטלוזא", "לפני", "חנוני", "אסורין", "מפני", "שמזלף", "יין", "עליהן", "וכן", "יין", "תפוחים", "של", "עובדי", "כוכבים", "הבאין", "מן", "האוצר", "ומן", "ההפתק", "ומן", "הסלולה", "מותרין", "הנמכר", "בקטלוזא", "אסור", "מפני", "שמערבין", "בו", "יין"]
def paragraph8 : List String := ["ת\"ר", "פעם", "א'", "חש", "רבי", "במעיו", "אמר", "כלום", "יש", "אדם", "שיודע", "יין", "תפוחים", "של", "עובדי", "כוכבים", "אסור", "או", "מותר", "אמר", "לפניו", "ר'", "ישמעאל", "ב\"ר", "יוסי", "פעם", "אחת", "חש", "אבא", "במעיו", "והביאו", "לו", "יין", "תפוחים", "של", "עובדי", "כוכבים", "של", "ע'", "שנה", "ושתה", "ונתרפא", "אמר", "לו", "כל", "כך", "היה", "בידך", "ואתה", "מצערני"]
def paragraph9 : List String := ["בדקו", "ומצאו", "עובד", "כוכבים", "אחד", "שהיה", "לו", "שלש", "מאות", "גרבי", "יין", "של", "תפוחים", "של", "ע'", "שנה", "ושתה", "ונתרפא", "אמר", "ברוך", "המקום", "שמסר", "עולמו", "לשומרים:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev permittedAppleWine (fromStore suspectMixed : Bool) := fromStore || !suspectMixed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 49).take 1 = ["רבי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 67).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 38).take 7 = ["הנמכר", "בקטלוזא", "אסור", "מפני", "שמערבין", "בו", "יין"]) ∧
    (permittedAppleWine false true = false ∧ permittedAppleWine true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 114).take 4 = ["ברוך", "המקום", "שמסר", "עולמו"]) ∧
    (permittedAppleWine true false = true ∧ permittedAppleWine true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppleWineFromTheStorehouse
