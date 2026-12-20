import VerifiedTalmud.Catalog
import VerifiedTalmud.AChangeInAuthorityAtBetrothal
/-! 4a:1–2, 4a:3, 4a:17. Reuse the Ketubot distinction between holding some authority and holding it alone. The father still participates in annulment but loses exclusive control on betrothal. This supplies a limited point of comparison for Rav Yehuda’s derivation. The baraita reads two stages in the phrases. Model their separate contributions by asking whether the earlier qualifying transition occurred. The later ground adds a release only if it was missed. Once the person has already left at the earlier stage there is no second release. This motivates considering a case without that stage. Abaye’s proposal and Mar bar Rav Ashi’s later account of initial sale are kept distinct. -/
namespace Talmud.TwoStagesOfReleaseInKiddushin
open Catalog

def paragraph1 : List String := ["יציאה", "דכוותה", "קא", "ממעט"]
def paragraph2 : List String := ["והא", "לא", "דמיא", "האי", "יציאה", "להאי", "יציאה", "התם", "נפקא", "לה", "מרשות", "אדון", "לגמרי", "והכא", "אכתי", "מיחסרא", "מסירה", "לחופה", "בהפרת", "נדרים", "מיהא", "נפקא", "לה", "מרשותיה", "דתנן", "נערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה"]
def paragraph3 : List String := ["והאי", "(שמות", "כא,", "יא)", "ויצאה", "חנם", "להכי", "הוא", "דאתא", "הא", "מבעי", "ליה", "לכדתניא", "דתניא", "ויצאה", "חנם", "אלו", "ימי", "בגרות", "אין", "כסף", "אלו", "ימי", "נערות"]
def paragraph17 : List String := ["אלא", "הכא", "חד", "גופא", "היא", "כי", "נפקא", "לה", "בנערות", "בגרות", "מאי", "בעיא", "גביה"]
def context3bp12 : List String := ["אלא", "מסתברא", "דכי", "קא", "ממעט"]
def context3bp5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "דאמר", "קרא", "(שמות", "כא,", "יא)", "ויצאה", "חנם", "אין", "כסף", "אין", "כסף", "לאדון", "זה", "אבל", "יש", "כסף", "לאדון", "אחר", "ומאן", "ניהו", "אב"]
def context4ap16 : List String := ["א\"ל", "אביי", "מי", "דמי", "התם", "תרי", "גופי", "נינהו", "דכי", "נמי", "כתב", "רחמנא", "תושב", "נרצע", "לא", "יאכל", "והדר", "כתב", "אידך", "הוה", "שכיר", "מילתא", "דאתיא", "בק\"ו", "ומילתא", "דאתיא", "בק\"ו", "טרח", "וכתב", "לה", "קרא"]
def context4ap18 : List String := ["אלא", "אמר", "אביי", "לא", "נצרכה", "אלא", "לבגר", "דאילונית"]
def context4ap21 : List String := ["אלא", "אמר", "מר", "בר", "רב", "אשי", "לא", "נצרכה", "אלא", "לעיקר", "זבינא", "דאילונית", "סד\"א", "דאתיא", "סימני", "נערות", "הוי", "זבינא", "דלא", "אתיא", "סימני", "נערות", "לא", "הוי", "זבינה", "זבינא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph17

def releasedAt (early late : Bool) := early || late
def needsLate (early late : Bool) := !early && late

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context4ap16.drop 0).take 2 = ["א\"ל", "אביי"]) else
  false

theorem limitedChange (s : Bool) :
    ((context3bp12.drop 0).take 5 = ["אלא", "מסתברא", "דכי", "קא", "ממעט"] ∧
     (context3bp5.drop 0).take 3 = ["אמר", "רב", "יהודה"] ∧
     (words.drop 0).take 4 = ["יציאה", "דכוותה", "קא", "ממעט"] ∧
     (words.drop 22).take 6 = ["בהפרת", "נדרים", "מיהא", "נפקא", "לה", "מרשותיה"] ∧
     (words.drop 31).take 4 = ["אביה", "ובעלה", "מפירין", "נדריה"]) ∧
    (AChangeInAuthorityAtBetrothal.exclusiveAuthority true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem otherUse (e l : Bool) :
    ((words.drop 49).take 10 = ["ויצאה", "חנם", "אלו", "ימי", "בגרות", "אין", "כסף", "אלו", "ימי", "נערות"]) ∧
    (releasedAt e l ≠ e ↔ needsLate e l = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

theorem samePerson (l : Bool) :
    (inPassage «abaye» = true ∧
     (context4ap18.drop 3).take 5 = ["לא", "נצרכה", "אלא", "לבגר", "דאילונית"] ∧
     (context4ap21.drop 6).take 6 = ["לא", "נצרכה", "אלא", "לעיקר", "זבינא", "דאילונית"] ∧
     (words.drop 61).take 11 = ["חד", "גופא", "היא", "כי", "נפקא", "לה", "בנערות", "בגרות", "מאי", "בעיא", "גביה"]) ∧
    (needsLate true l = false ∧ (needsLate false l ≠ needsLate true l ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoStagesOfReleaseInKiddushin
