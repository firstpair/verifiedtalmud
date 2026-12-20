import VerifiedTalmud.Catalog
/-! 102b:7, 102b:8, 102b:10, 102b:14. In the fixed structures listed here, replacement itself reaches the liability described for forceful fastening of the movable object. Compare liability only, holding the other conditions constant. The mishna’s Temple allowance concerns restoration. Separate this two-factor rule from the later report of Mar bar Rav Ashi about his father Rav Ashi and a pad that fell onto a pillow. In Rabbi Yehuda’s account the wound can be cleaned section by section. The concern modeled here is spreading ointment on the dressing. Liability in this clause requires the spreading itself. Reuse the two restrictions for a string, distinguishing a repair from first tying. The neighboring discussion of knots and bows concerns the manner of repair. -/
namespace Talmud.RestorationInTheTemple
open Catalog

def paragraph7 : List String := ["של", "בור", "ושל", "דות", "ושל", "יציע", "לא", "יחזיר", "ואם", "החזיר", "חייב", "חטאת:"]
def paragraph8 : List String := ["מתני׳", "מחזירין", "רטיה", "במקדש", "אבל", "לא", "במדינה", "אם", "בתחילה", "כאן", "וכאן", "אסור:"]
def paragraph10 : List String := ["ורטיה", "עצמה", "לא", "יקנח", "מפני", "שהוא", "ממרח", "ואם", "מירח", "חייב", "חטאת"]
def paragraph14 : List String := ["מתני׳", "קושרין", "נימא", "במקדש", "אבל", "לא", "במדינה", "ואם", "בתחילה", "כאן", "וכאן", "אסור:"]
def context102bp9 : List String := ["גמ׳", "תנו", "רבנן", "רטיה", "שפרשה", "מעל", "גבי", "מכה", "מחזירין", "בשבת", "ר'", "יהודה", "אומר", "הוחלקה", "למטה", "דוחקה", "למעלה", "למעלה", "דוחקה", "למטה", "ומגלה", "מקצת", "הרטיה", "ומקנח", "פי", "המכה", "וחוזר", "ומגלה", "מקצת", "רטיה", "ומקנח", "פי", "המכה"]
def context102bp12 : List String := ["אמר", "מר", "בר", "רב", "אשי", "הוה", "קאימנא", "קמיה", "אבא", "נפלה", "ליה", "אבי", "סדיא", "וקא", "מהדר", "ליה", "אמינא", "ליה", "לא", "סבר", "לה", "מר", "להא", "דאמר", "רב", "חסדא", "מחלוקת", "שפירשה", "על", "גבי", "כלי", "אבל", "פירשה", "על", "גבי", "קרקע", "אסור", "ואמר", "שמואל", "הלכה", "כרבי", "יהודה"]
def context102bp6 : List String := ["גמ׳", "תנו", "רבנן", "ציר", "דלת", "שידה", "תיבה", "ומגדל", "במקדש", "מחזירין", "במדינה", "דוחקין", "והעליון", "כאן", "וכאן", "לא", "יחזיר", "גזרה", "שמא", "יתקע", "ואם", "תקע", "חייב", "חטאת"]
def context102bp13 : List String := ["אמר", "לי", "לא", "שמיע", "לי", "כלומר", "לא", "סבירא", "לי:"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph10 ++ paragraph14

def hinge (attached forced : Bool) := attached || forced
def restore (temple newWork : Bool) := temple && !newWork
def spreading (pad smear : Bool) := pad && smear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context102bp9.drop 11).take 2 = ["יהודה", "אומר"]) else
  if p = «mar-b-rav-ashi» then decide ((context102bp12.drop 0).take 5 = ["אמר", "מר", "בר", "רב", "אשי"]) else
  if p = «rav-ashi» then decide ((context102bp12.drop 7).take 2 = ["קמיה", "אבא"]) else
  false

theorem fixture (f : Bool) :
    ((context102bp6.drop 17).take 7 = ["גזרה", "שמא", "יתקע", "ואם", "תקע", "חייב", "חטאת"] ∧
     (words.drop 0).take 12 = ["של", "בור", "ושל", "דות", "ושל", "יציע", "לא", "יחזיר", "ואם", "החזיר", "חייב", "חטאת:"]) ∧
    (hinge true f = true ∧ (hinge true f ≠ hinge false f ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem pad (first site : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-ashi» = true ∧
     (context102bp13.drop 2).take 7 = ["לא", "שמיע", "לי", "כלומר", "לא", "סבירא", "לי:"] ∧
     (words.drop 13).take 11 = ["מחזירין", "רטיה", "במקדש", "אבל", "לא", "במדינה", "אם", "בתחילה", "כאן", "וכאן", "אסור:"]) ∧
    ((restore true first ≠ restore false first ↔ first = false) ∧ restore site true = false) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases site <;> decide

theorem cleaning (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 11 = ["ורטיה", "עצמה", "לא", "יקנח", "מפני", "שהוא", "ממרח", "ואם", "מירח", "חייב", "חטאת"]) ∧
    (spreading true s ≠ spreading false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem harp (t n : Bool) :
    ((words.drop 36).take 11 = ["קושרין", "נימא", "במקדש", "אבל", "לא", "במדינה", "ואם", "בתחילה", "כאן", "וכאן", "אסור:"]) ∧
    ((restore t n = true ↔ t = true ∧ n = false) ∧ restore false false = restore true true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

end Talmud.RestorationInTheTemple
