import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoExpressMentionsOfGoats
/-! 117b:1, 117b:2–3, 117b:4, 117b:12. Use the same generalization test as for the two mentions of goats. The cited limitations prevent general transfer even for an interpreter willing to generalize from two parallel texts. Take the allocations in textual order. The three slots do not repeat a category and leave invalidating intention outside the list. Use the cited criterion for what is permitted through another rite. Blood itself serves as a permitting element here. The fourth proposed entry is exactly the complement of the named three exclusions in this comparison. The school of Rabbi Yishmael illustrates combining protective coverings for the lighter category with seeds. For a carcass, the following exposition distinguishes touching via the hide from using the hide to complete the amount. Use a common scale to isolate the difference. -/
namespace Talmud.ExclusionsAndTheHandleOfAHide
open Catalog

def paragraph1 : List String := ["מיעוטי", "כתיבי", "הכא", "כתיב", "(ויקרא", "ו,", "ג)", "ושמו", "התם", "כתיב", "(דברים", "כא,", "ו)", "הערופה"]
def paragraph2 : List String := ["ותלתא", "קראי", "ל\"ל", "בדם"]
def paragraph3 : List String := ["חד", "למעוטי", "מנותר", "וחד", "למעוטי", "ממעילה", "וחד", "למעוטי", "מטומאה"]
def paragraph4 : List String := ["אבל", "מפגול", "לא", "צריך", "קרא", "דתנן", "כל", "שיש", "לו", "מתירין", "בין", "לאדם", "ובין", "למזבח", "חייבין", "עליו", "משום", "פגול", "ודם", "גופיה", "מתיר", "הוא:"]
def paragraph12 : List String := ["ולא", "שומרים", "לטומאה", "חמורה", "מנלן", "דתנו", "רבנן", "(ויקרא", "יא,", "לט)", "בנבלתה", "ולא", "בעור", "שאין", "עליו", "כזית", "בשר"]
def context117bp11 : List String := ["שומרים", "לטומאה", "קלה", "מנלן", "דתנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "יא,", "לז)", "על", "כל", "זרע", "זרוע", "כדרך", "שבני", "אדם", "מוציאין", "לזריעה", "חטה", "בקליפתה", "ושעורה", "בקליפתה", "ועדשים", "בקליפתן"]
def context117ap17 : List String := ["הניחא", "למ\"ד", "אין", "מלמדין", "אלא", "למאן", "דאמר", "מלמדין", "מאי", "איכא", "למימר", "תרי"]
def context117ap16 : List String := ["אלא", "משום", "דהואי", "תרומת", "הדשן", "ועגלה", "ערופה", "שני", "כתובים", "הבאין", "כאחד", "וכל", "שני", "כתובים", "הבאין", "כאחד", "אין", "מלמדין"]
def context118ap1 : List String := ["יכול", "הנוגע", "כנגד", "בשר", "מאחוריו", "לא", "יהא", "טמא", "תלמוד", "לומר", "(ויקרא", "יא,", "כד)", "יטמא"]
def context118ap2 : List String := ["מאי", "קאמר", "אמר", "רבא", "ואמרי", "לה", "כדי", "חסורי", "מיחסרא", "והכי", "קתני", "בנבלתה", "ולא", "בעור", "שאין", "עליו", "כזית", "בשר", "ועור", "משלימו", "לכזית"]
def context118ap4 : List String := ["תלמוד", "לומר", "יטמא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph12

inductive Liability where
  | leftover | misuse | impurity | invalidIntent
  deriving DecidableEq
open Liability
def needsText := [leftover, misuse, impurity]
def threshold (meat hide minimum : Nat) (combine : Bool) :=
  minimum ≤ meat + if combine then hide else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context117bp11.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem twoLimits (policy : Bool) :
    ((context117ap17.drop 4).take 8 = ["אלא", "למאן", "דאמר", "מלמדין", "מאי", "איכא", "למימר", "תרי"] ∧
     (context117ap16.drop 3).take 4 = ["תרומת", "הדשן", "ועגלה", "ערופה"] ∧
     (words.drop 0).take 4 = ["מיעוטי", "כתיבי", "הכא", "כתיב"] ∧
     (words.drop 7).take 3 = ["ושמו", "התם", "כתיב"] ∧
     (words.drop 13).take 1 = ["הערופה"]) ∧
    (TwoExpressMentionsOfGoats.transferable true policy true = false ∧ TwoExpressMentionsOfGoats.transferable true true false = true) := by
  refine ⟨by decide, ?_⟩
  cases policy <;> decide

theorem threeUses :
    ((words.drop 14).take 4 = ["ותלתא", "קראי", "ל\"ל", "בדם"] ∧
     (words.drop 18).take 9 = ["חד", "למעוטי", "מנותר", "וחד", "למעוטי", "ממעילה", "וחד", "למעוטי", "מטומאה"]) ∧
    (needsText.Nodup ∧ needsText.length = 3 ∧ invalidIntent ∉ needsText) := by
  refine ⟨by decide, ?_⟩
  decide

theorem fourth (l : Liability) :
    ((words.drop 27).take 5 = ["אבל", "מפגול", "לא", "צריך", "קרא"] ∧
     (words.drop 45).take 4 = ["ודם", "גופיה", "מתיר", "הוא:"]) ∧
    (l ∉ needsText ↔ l = invalidIntent) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem weight (m h t : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context118ap1.drop 0).take 5 = ["יכול", "הנוגע", "כנגד", "בשר", "מאחוריו"] ∧
     (context118ap2.drop 18).take 3 = ["ועור", "משלימו", "לכזית"] ∧
     (context118ap4.drop 0).take 3 = ["תלמוד", "לומר", "יטמא"] ∧
     (words.drop 49).take 5 = ["ולא", "שומרים", "לטומאה", "חמורה", "מנלן"] ∧
     (words.drop 60).take 6 = ["ולא", "בעור", "שאין", "עליו", "כזית", "בשר"]) ∧
    ((threshold m h t true ∧ ¬threshold m h t false) ↔ m < t ∧ t ≤ m+h) := by
  refine ⟨by decide, ?_⟩
  simp [threshold]
  omega

end Talmud.ExclusionsAndTheHandleOfAHide
