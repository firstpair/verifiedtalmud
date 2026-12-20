import VerifiedTalmud.Catalog
/-! 69a:6–7, 69a:9–10, 69a:14–16. Fix reaped grain sown again before the omer and still unrooted then. Compare treating it as stored goods or as part of the ground. The first two coordinates describe removal for eating and the possible monetary claim without a stated count. Neither branch is chosen. Rava gives an independent remedy for measured discrepancies. The second coordinate includes that remedy. With an unspecified quantity it instead tracks the same movable-property distinction as the oath, conditional on the ordinary prerequisites. The text leaves the classification unresolved. Rami bar Ḥama’s revised question concerns whether the material counts as digested before manufacture. Hold an existing vessel unchanged in the rejected reading. For a new basket test both material classifications, without resolving the comparison with flesh and bone. -/
namespace Talmud.SownGrainAndTheBasket
open Catalog

def paragraph6 : List String := ["לא", "צריכא", "דחצדינהו", "וזרעינהו", "קודם", "לעומר", "ואתא", "עומר", "וחליף", "עלייהו", "וקא", "מיבעיא", "ליה", "מהו", "לנקוטי", "ומיכל", "מינייהו", "כמאן", "דשדייא", "בכדא", "דמיא", "ושרינהו", "עומר", "או", "דלמא", "בטיל", "להו", "לגבי", "ארעא"]
def paragraph7 : List String := ["יש", "להן", "אונאה", "או", "אין", "להן", "אונאה"]
def paragraph9 : List String := ["אלא", "דאמר", "ליה", "שדאי", "בה", "כדבעי", "לה", "ואתו", "סהדי", "ואמרי", "דלא", "שדא", "בה", "כדבעי", "לה", "יש", "להן", "אונאה", "דכמאן", "דשדייא", "בכדא", "דמיא", "ויש", "להן", "אונאה", "או", "דלמא", "בטיל", "להו", "לגבי", "ארעא"]
def paragraph10 : List String := ["נשבעין", "עליהן", "או", "אין", "נשבעין", "עליהן", "כדשדייא", "בכדא", "דמיא", "וכמטלטלי", "דמו", "ונשבעין", "עליהן", "או", "דלמא", "בטיל", "להו", "אגב", "ארעא", "וכמקרקעי", "דמו", "ואין", "נשבעין", "עליהן", "תיקו"]
def paragraph14 : List String := ["בעי", "רמי", "בר", "חמא", "פיל", "שבלע", "כפיפה", "מצרית", "והקיאה", "דרך", "בית", "הרעי", "מהו", "למאי"]
def paragraph15 : List String := ["אילימא", "למבטל", "טומאתה", "תנינא", "כל", "הכלים", "יורדין", "לידי", "טומאתן", "במחשבה", "ואין", "עולין", "מטומאתן", "אלא", "בשינוי", "מעשה"]
def paragraph16 : List String := ["לא", "צריכא", "דבלע", "הוצין", "ועבדינהו", "כפיפה", "מצרית", "מי", "הוה", "עיכול", "הוה", "ליה"]
def context69ap4 : List String := ["בעי", "רבא", "בר", "רב", "חנן", "חטין", "שזרען", "בקרקע", "עומר", "מתירן", "או", "אין", "עומר", "מתירן", "היכי", "דמי", "אי", "דאשרוש", "תנינא", "אי", "דלא", "אשרוש", "תנינא"]
def context69ap8 : List String := ["היכי", "דמי", "אילימא", "דאמר", "ליה", "שדאי", "בה", "שיתא", "ואתו", "סהדי", "ואמרי", "דלא", "שדא", "בה", "אלא", "חמשה", "והאמר", "רבא", "כל", "דבר", "שבמדה", "ושבמשקל", "ושבמנין", "אפילו", "פחות", "מכדי", "אונאה", "חוזר"]
def context69ap5 : List String := ["דתנן", "אם", "השרישו", "קודם", "לעומר", "עומר", "מתירן", "ואם", "לאו", "אסורין", "עד", "שיבא", "עומר", "הבא"]
def context69bp1 : List String := ["ככלי", "גללים", "ככלי", "אדמה", "ואין", "מקבלין", "טומאה", "דאמר", "מר", "כלי", "אבנים", "וכלי", "גללים", "וכלי", "אדמה", "אין", "מקבלין", "טומאה", "לא", "מדברי", "תורה", "ולא", "מדברי", "סופרים", "או", "דלמא", "לא", "הוי", "עיכול"]
def context69bp3 : List String := ["שאני", "בשר", "דרכיך", "ולפשוט", "מסיפא", "וטמאו", "את", "העצמות", "שאני", "עצמות", "דאקושי", "טפי"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph9 ++ paragraph10 ++ paragraph14 ++ paragraph15 ++ paragraph16

def kernelCases (movable specificCount : Bool) :=
  (movable, specificCount || movable, movable)
def basket (digested after : Bool) := !(after && digested)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((context69ap4.drop 1).take 4 = ["רבא", "בר", "רב", "חנן"]) else
  if p = «rava» then decide ((context69ap8.drop 16).take 2 = ["והאמר", "רבא"]) else
  if p = «rami-b-hama» then decide ((words.drop 93).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem collected (m : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     (context69ap5.drop 1).take 6 = ["אם", "השרישו", "קודם", "לעומר", "עומר", "מתירן"] ∧
     (words.drop 17).take 6 = ["כמאן", "דשדייא", "בכדא", "דמיא", "ושרינהו", "עומר"] ∧
     (words.drop 29).take 7 = ["יש", "להן", "אונאה", "או", "אין", "להן", "אונאה"]) ∧
    ((kernelCases m false).1 = (kernelCases m false).2.1 ∧ kernelCases m false ≠ kernelCases (!m) false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem claims (m q : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «rava» = true ∧
     (context69ap8.drop 18).take 10 = ["כל", "דבר", "שבמדה", "ושבמשקל", "ושבמנין", "אפילו", "פחות", "מכדי", "אונאה", "חוזר"] ∧
     (words.drop 39).take 4 = ["שדאי", "בה", "כדבעי", "לה"] ∧
     (words.drop 86).take 6 = ["וכמקרקעי", "דמו", "ואין", "נשבעין", "עליהן", "תיקו"]) ∧
    ((kernelCases m q).2.1 ≠ (kernelCases m q).2.2 ↔ q = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases q <;> decide

theorem rawMaterials (after : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (context69bp1.drop 0).take 7 = ["ככלי", "גללים", "ככלי", "אדמה", "ואין", "מקבלין", "טומאה"] ∧
     (context69bp1.drop 24).take 5 = ["או", "דלמא", "לא", "הוי", "עיכול"] ∧
     (context69bp3.drop 8).take 4 = ["שאני", "עצמות", "דאקושי", "טפי"] ∧
     (words.drop 96).take 4 = ["פיל", "שבלע", "כפיפה", "מצרית"] ∧
     (words.drop 116).take 6 = ["ואין", "עולין", "מטומאתן", "אלא", "בשינוי", "מעשה"] ∧
     (words.drop 124).take 8 = ["דבלע", "הוצין", "ועבדינהו", "כפיפה", "מצרית", "מי", "הוה", "עיכול"]) ∧
    (basket true after ≠ basket false after ↔ after = true) := by
  refine ⟨by decide, ?_⟩
  cases after <;> decide

end Talmud.SownGrainAndTheBasket
