import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49a:1–2, 49a:5–6. Compare later explanations by the signers. Both reject an oral claim of a trust document. The difference concerns an oral report of a prior protest. Assume a valid written protest is independently effective. Assume an effective advance waiver as the school of Rabbi Yannai explains with reference to Rav Kahana. Tolerated use within marriage can still explain his access. -/
namespace Talmud.OralRetractionAndMaritalRights
open Catalog

def paragraph1 : List String := ["אין", "נאמנים", "מודעא", "היו", "דברינו", "אין", "נאמנין"]
def paragraph2 : List String := ["הני", "מילי", "על", "פה", "דלא", "אתי", "על", "פה", "ומרעא", "לשטרא", "אבל", "בשטרא", "אתי", "שטרא", "ומרעא", "לשטרא"]
def paragraph5 : List String := ["ולא", "לאיש", "חזקה", "בנכסי", "אשתו", "וכו':", "פשיטא", "כיון", "דאית", "ליה", "לפירא", "פירא", "הוא", "דקאכיל"]
def paragraph6 : List String := ["לא", "צריכא", "דכתב", "לה", "דין", "ודברים", "אין", "לי", "בנכסייך"]
def context49ap3 : List String := ["גופא", "אמר", "רב", "נחמן", "אמנה", "היו", "דברינו", "אין", "נאמנין", "מודעא", "היו", "דברינו", "אין", "נאמנין"]
def context49ap4 : List String := ["ומר", "בר", "רב", "אשי", "אמר", "אמנה", "היו", "דברינו", "אין", "נאמנין", "מודעא", "היו", "דברינו", "נאמנין", "מאי", "טעמא", "שזה", "ניתן", "ליכתב", "וזה", "לא", "ניתן", "ליכתב:"]
def context49ap8 : List String := ["אמרי", "לה", "דבי", "רבי", "ינאי", "מתניתין", "בכותב", "לה", "ועודה", "ארוסה", "וכדרב", "כהנא", "דאמר", "רב", "כהנא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph6

def rebuts (mar protest written : Bool) := protest && (mar || written)
def ordinaryAccess (entitled familyTolerance : Bool) := entitled || familyTolerance

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context49ap3.drop 1).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «mar-b-rav-ashi» then decide ((context49ap4.drop 0).take 4 = ["ומר", "בר", "רב", "אשי"]) else
  if p = «rabbi-yannai» then decide ((context49ap8.drop 2).take 3 = ["דבי", "רבי", "ינאי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context49ap8.drop 12).take 3 = ["דאמר", "רב", "כהנא"]) else
  false

theorem forms (protest written : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 2).take 5 = ["מודעא", "היו", "דברינו", "אין", "נאמנין"] ∧
     (words.drop 17).take 6 = ["אבל", "בשטרא", "אתי", "שטרא", "ומרעא", "לשטרא"]) ∧
    ((rebuts true protest written ≠ rebuts false protest written ↔ protest = true ∧ written = false)) := by
  refine ⟨by decide, ?_⟩
  cases protest <;> cases written <;> decide

theorem useAfterWaiver (tolerated : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 30).take 7 = ["כיון", "דאית", "ליה", "לפירא", "פירא", "הוא", "דקאכיל"] ∧
     (words.drop 39).take 7 = ["דכתב", "לה", "דין", "ודברים", "אין", "לי", "בנכסייך"]) ∧
    ((ordinaryAccess false tolerated = ordinaryAccess true tolerated ↔ tolerated = true)) := by
  refine ⟨by decide, ?_⟩
  cases tolerated <;> decide

end Talmud.OralRetractionAndMaritalRights
