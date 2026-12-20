import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:5, 36b:13–14. In Rava’s support for Rabbi Abba’s report about Rabbi Yehuda, isolate the case of one intention later confirmed. The objection withholds the extension to a different second thought. Rav Ḥisda reports Rav Dimi bar Ḥinnana’s statement. Both replies to Rava distinguish portions already fit for the altar from items not yet fit for either destination. This challenges the proof alone. -/
namespace Talmud.OneThoughtAndTwo
open Catalog

def paragraph5 : List String := ["ולא", "היא", "התם", "הוא", "חדא", "מחשבה", "היא", "הכא", "תרי", "מחשבות"]
def paragraph13 : List String := ["ולא", "היא", "התם", "אימורי", "קדשים", "קלים", "חזו", "לגבוה", "לאפוקי", "בשר", "פסח", "שלא", "הוצלה", "ולחמי", "תודה", "שלא", "הורמו", "דלא", "חזו", "לא", "לגבוה", "ולא", "להדיוט"]
def paragraph14 : List String := ["(לישנא", "אחרינא", "הא", "אימורין", "לא", "חזו", "ולא", "היא", "הנך", "חזו", "למילתייהו", "והני", "לא", "חזו", "כלל):"]
def context36bp4 : List String := ["אמר", "רבא", "תדע", "דפיגול", "לפני", "זריקה", "לא", "כלום", "הוא", "ואתיא", "זריקה", "וקבעה", "לה", "בפיגול"]
def context36bp3 : List String := ["אמר", "רבי", "אבא", "ומודה", "רבי", "יהודה", "שחוזר", "וקובעו", "לפיגול"]
def context36bp10 : List String := ["אמר", "רב", "חסדא", "מרגלא", "בפומיה", "דרב", "דימי", "בר", "חיננא", "בשר", "פסח", "שלא", "הוצלה", "ולחמי", "תודה", "שלא", "הורמו", "חייבין", "עליהן", "משום", "טומאה"]
def context36bp11 : List String := ["אמר", "רבא", "תדע", "דתניא", "(ויקרא", "ז", "כ)", "\"אשר", "לה'\"", "לרבות", "אימורי", "קדשים", "קלים", "לטומאה"]
def words : List String := paragraph5 ++ paragraph13 ++ paragraph14

def established (first other application : Bool) := first && !other && application
def anyUse (human altar : Bool) := human || altar

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context36bp4.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-abba» then decide ((context36bp3.drop 1).take 2 = ["רבי", "אבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context36bp3.drop 4).take 2 = ["רבי", "יהודה"]) else
  if p = «rav-chisda» then decide ((context36bp10.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav-dimi-b-hinnana» then decide ((context36bp10.drop 5).take 4 = ["דרב", "דימי", "בר", "חיננא"]) else
  false

theorem identityOfTheIntention (p a other : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["התם", "הוא", "חדא", "מחשבה", "היא", "הכא", "תרי", "מחשבות"]) ∧
    (established p false a ≠ established p other a ↔ p = true ∧ a = true ∧ other = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> cases other <;> decide

theorem fitForItsOwnUse (h a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-dimi-b-hinnana» = true ∧
     (context36bp11.drop 9).take 5 = ["לרבות", "אימורי", "קדשים", "קלים", "לטומאה"] ∧
     (words.drop 16).take 2 = ["חזו", "לגבוה"] ∧
     (words.drop 27).take 6 = ["דלא", "חזו", "לא", "לגבוה", "ולא", "להדיוט"] ∧
     (words.drop 41).take 7 = ["הנך", "חזו", "למילתייהו", "והני", "לא", "חזו", "כלל):"]) ∧
    (anyUse h a ≠ h ↔ a = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

end Talmud.OneThoughtAndTwo
