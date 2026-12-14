import VerifiedTalmud.Catalog
/-! 60b:4–6. The flags record that the ware is old and that it was adorned. Bare Rabba is taken as Rabba bar Naḥmani. The flags record a purchase and the slave’s age. Rava declined; Rav Pappa bar Shmuel bought him. -/
namespace Talmud.AdorningNewAndOldWares
open Catalog

def paragraph4 : List String := ["שמואל", "שרא", "למרמא", "תומי", "לסרבלא", "רב", "יהודה", "שרא", "לכסכוסי", "קרמי", "רבה", "שרא", "למידק", "צרדי", "רבא", "שרא", "לצלומי", "גירי", "רב", "פפא", "בר", "שמואל", "שרא", "לצלומי", "דיקולי", "והא", "אנן", "תנן", "אין", "מפרכסין", "לא", "את", "האדם", "ולא", "את", "הבהמה", "ולא", "את", "הכלים", "לא", "קשיא", "הא", "בחדתי", "הא", "בעתיקי"]
def paragraph5 : List String := ["פירכוס", "דאדם", "מאי", "היא", "כי", "הא", "דההוא", "עבדא", "סבא", "דאזל", "צבעיה", "לרישיה", "ולדיקניה", "אתא", "לקמיה", "דרבא", "אמר", "ליה", "זיבנן", "אמר", "ליה", "יהיו", "עניים", "בני", "ביתך"]
def paragraph6 : List String := ["אתא", "לקמיה", "דרב", "פפא", "בר", "שמואל", "זבניה", "יומא", "חד", "א\"ל", "אשקיין", "מיא", "אזל", "חווריה", "לרישיה", "ולדיקניה", "א\"ל", "חזי", "דאנא", "קשיש", "מאבוך", "קרי", "אנפשיה", "(משלי", "יא,", "ח)", "צדיק", "מצרה", "נחלץ", "ויבא", "אחר", "תחתיו:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayAdorn (old adorned : Bool) := !(old && adorned)
abbrev burdened (bought slaveOld : Bool) := bought && slaveOld

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["שמואל", "שרא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["רב", "יהודה", "שרא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 2 = ["רבה", "שרא"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["רבא", "שרא"]) else
  if p = «rav-pappa-b-shmuel» then decide ((words.drop 18).take 5 = ["רב", "פפא", "בר", "שמואל", "שרא"]) else
  false

theorem textualCase (o a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa-b-shmuel» = true ∧
     (words.drop 39).take 6 = ["לא", "קשיא", "הא", "בחדתי", "הא", "בעתיקי"]) ∧
    (mayAdorn o a = false ↔ o = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa-b-shmuel» = true ∧
     (words.drop 70).take 7 = ["אתא", "לקמיה", "דרב", "פפא", "בר", "שמואל", "זבניה"]) ∧
    (burdened b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AdorningNewAndOldWares
