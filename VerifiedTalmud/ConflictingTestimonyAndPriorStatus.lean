import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:1–2, 31a:6, 31a:7–8, 31a:11. For Rabba’s reply, compare the original presumption with the inference that marriage to the surviving brother is permitted. The risk is a change from an initially prohibitive status. Use the alternative reply. Observers might think the court resolved the document issue, but see no means of establishing who died first in the collapse. Test the effect of that perceived resolution. Represent proximity by strictly smaller distance. Precisely at equality neither side is closer. This is the doubtful case for which ḥalitza is cited, before the reply distinguishing witness groups. Apply the same cancellation to two equally opposed pairs in the challenge and in Rav Ashi’s property example. The model concerns only balanced testimony. Varying the prior status still changes the result. -/
namespace Talmud.ConflictingTestimonyAndPriorStatus
open Catalog

def paragraph1 : List String := ["כיון", "דקא", "מצרכת", "חליצה", "מידע", "ידעי", "דחומרא", "בעלמא", "הוא", "א\"ה", "גירושין", "נמי", "ליתני", "וליצרכה", "חליצה", "ומידע", "ידעי", "דחומרא", "בעלמא", "הוא"]
def paragraph2 : List String := ["אם", "אתה", "אומר", "חולצת", "מתייבמת", "הכא", "נמי", "אם", "אתה", "אומר", "חולצת", "מתייבמת", "ותתייבם", "ואין", "בכך", "כלום", "אחזקה", "קא", "קיימא"]
def paragraph6 : List String := ["אי", "נמי", "גירושין", "דקיימא", "ערוה", "דקא", "מוכח", "וצרתה", "קמצרכת", "לה", "חליצה", "אמרי", "קמו", "ביה", "רבנן", "בגיטא", "דגיטא", "מעליא", "הוא", "ואתו", "לייבומי", "לצרה", "מפולת", "מי", "קמו", "בהו", "רבנן", "במפולת"]
def paragraph7 : List String := ["וגבי", "גירושין", "מי", "לא", "תנן", "והתנן", "היתה", "עומדת", "ברה\"ר", "וזרקו", "לה", "קרוב", "לה", "מגורשת", "קרוב", "לו", "אינה", "מגורשת", "מחצה", "על", "מחצה", "מגורשת", "ואינה", "מגורשת"]
def paragraph8 : List String := ["ואמרינן", "למאי", "הלכתא", "דאי", "כהן", "הוא", "אסורה", "ליה", "ואי", "ערוה", "היא", "צרתה", "בעיא", "חליצה", "ולא", "אמרינן", "שאם", "אתה", "אומר", "חולצת", "מתייבמת"]
def paragraph11 : List String := ["קיימי", "עדים", "וקאמרי", "קרוב", "לה", "ואת", "אמרת", "תתייבם", "ואין", "בכך", "כלום", "ותו", "בשתי", "כיתי", "עדים", "נמי", "ספיקא", "דרבנן", "היא", "דאמרי'", "אוקי", "תרי", "לבהדי", "תרי", "ואשה", "אוקמה", "אחזקה"]
def context30bp10 : List String := ["מאי", "טעמא", "אמר", "רבה", "אשה", "זו", "בחזקת", "היתר", "לשוק", "עומדת", "ומספק", "אתה", "בא", "לאוסרה", "אל", "תאסרנה", "מספק"]
def context30bp14 : List String := ["ואי", "נמי", "זימנין", "דאתא", "אחר", "ומקדש", "לה", "לדידה", "קדושי", "ודאי", "וכיון", "דאסר", "לה", "מר", "לצרה", "לייבומי", "אמרי", "דקמא", "קדושין", "ודבתרא", "לאו", "קדושין"]
def context31ap3 : List String := ["איתיביה", "אביי", "נפל", "הבית", "עליו", "ועל", "בת", "אחיו", "ואין", "ידוע", "איזה", "מהם", "מת", "ראשון", "צרתה", "חולצת", "ולא", "מתייבמת"]
def context31ap9 : List String := ["הא", "איתמר", "עלה", "רבה", "ורב", "יוסף", "דאמרי", "תרווייהו", "הכא", "בשתי", "כיתי", "עדים", "עסקינן", "אחת", "אומרת", "קרוב", "לה", "ואחת", "אומרת", "קרוב", "לו", "דהוה", "ליה", "ספיקא", "דאורייתא", "ומתניתין", "דהכא", "בכת", "אחת", "דה\"ל", "ספיקא", "דרבנן"]
def context31ap12 : List String := ["מידי", "דהוה", "אנכסי", "דבר", "שטיא", "דבר", "שטיא", "זבין", "נכסי", "אתו", "בי", "תרי", "ואמרי", "כשהוא", "חלים", "זבין", "ואתו", "בי", "תרי", "ואמרו", "כשהוא", "שוטה", "זבין", "ואמר", "רב", "אשי", "אוקי", "תרי", "להדי", "תרי"]
def context31bp1 : List String := ["וארעא", "אוקמא", "בחזקת", "בר", "שטיא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph11

def mistakenPermission (presumedPermitted inference : Bool) :=
  inference && !presumedPermitted
def retained (old : Bool) (positive negative : Nat) :=
  if positive = negative then old else decide (negative < positive)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context30bp10.drop 2).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((context31ap3.drop 0).take 2 = ["איתיביה", "אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context31ap9.drop 4).take 2 = ["ורב", "יוסף"]) else
  if p = «bar-shatya» then decide ((context31ap12.drop 3).take 2 = ["דבר", "שטיא"]) else
  if p = «rav-ashi» then decide ((context31ap12.drop 23).take 3 = ["ואמר", "רב", "אשי"]) else
  false

theorem precaution (p i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context30bp14.drop 8).take 2 = ["קדושי", "ודאי"] ∧
     (words.drop 4).take 5 = ["מידע", "ידעי", "דחומרא", "בעלמא", "הוא"] ∧
     (words.drop 36).take 3 = ["אחזקה", "קא", "קיימא"]) ∧
    (mistakenPermission p i = true ↔ i = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem unresolvableCollapse (appearsResolved : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 61).take 6 = ["מפולת", "מי", "קמו", "בהו", "רבנן", "במפולת"]) ∧
    (mistakenPermission false appearsResolved ≠ mistakenPermission false false ↔ appearsResolved = true) := by
  refine ⟨by decide, ?_⟩
  cases appearsResolved <;> decide

theorem equalDistance (x y : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 85).take 6 = ["מחצה", "על", "מחצה", "מגורשת", "ואינה", "מגורשת"] ∧
     (words.drop 99).take 6 = ["ואי", "ערוה", "היא", "צרתה", "בעיא", "חליצה"]) ∧
    ((¬ x < y) ∧ (¬ y < x) ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  omega

theorem offsettingPairs (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «bar-shatya» = true ∧
     (context31bp1.drop 0).take 5 = ["וארעא", "אוקמא", "בחזקת", "בר", "שטיא"] ∧
     (words.drop 132).take 7 = ["אוקי", "תרי", "לבהדי", "תרי", "ואשה", "אוקמה", "אחזקה"]) ∧
    (retained p 2 2 = p ∧ retained p 2 2 ≠ retained (!p) 2 2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ConflictingTestimonyAndPriorStatus
