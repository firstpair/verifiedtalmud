import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:3, 27a:5–7, 27a:10, 27a:12–13. Use the edition’s expansion into Rav Kahana, Rav Yeimar and the school of Rabbi Yishmael. Their three distinct entries preserve that order even though the three discussions converge. Assign the location rule to received teaching and the distinct prohibition on splitting to the verse. On that allocation the first conclusion is independent of the verse while the second varies with it. Following the objection involving the nose, the same separation reappears. Keeping the verse in hand still leaves the combined set of conclusions dependent on the received rule. The objection about the tongue brings back the five traditional details. On the same allocation, failure of either input loses at least one of the two conclusions even if the other remains. -/
namespace Talmud.ThreeReadingsAndOneResidualRule
open Catalog

def paragraph3 : List String := ["(כמ\"ש", "סימן)"]
def paragraph5 : List String := ["ואימא", "מזנבו", "שח", "מכלל", "שזקוף", "בעינן", "והא", "שח", "ועומד", "הוא", "ואימא", "מאזנו", "בעינן", "דם", "הנפש", "וליכא"]
def paragraph6 : List String := ["ואימא", "דקרע", "ואזיל", "עד", "דם", "הנפש", "ותו", "שהייה", "דרסה", "חלדה", "הגרמה", "ועיקור", "מנלן", "אלא", "גמרא", "שחיטה", "מן", "הצואר", "נמי", "גמרא"]
def paragraph7 : List String := ["וקרא", "למאי", "אתא", "דלא", "לשוייה", "גיסטרא"]
def paragraph10 : List String := ["וקרא", "למאי", "אתא", "דלא", "לשוייה", "גיסטרא"]
def paragraph12 : List String := ["ואימא", "מלשונו", "בעינן", "דם", "הנפש", "וליכא", "ואימא", "דקרע", "ואזיל", "עד", "דם", "הנפש", "ותו", "שהייה", "דרסה", "חלדה", "הגרמה", "ועיקור", "מנלן", "אלא", "גמרא", "שחיטה", "מן", "הצואר", "נמי", "גמרא"]
def paragraph13 : List String := ["וקרא", "למאי", "אתא", "דלא", "לשוייה", "גיסטרא"]
def context27ap4 : List String := ["אמר", "רב", "כהנא", "מנין", "לשחיטה", "שהיא", "מן", "הצואר", "שנאמר", "(ויקרא", "א,", "ה)", "ושחט", "את", "בן", "הבקר", "ממקום", "ששח", "חטהו", "ממאי", "דהאי", "חטהו", "לישנא", "דדכויי", "הוא", "דכתיב", "(ויקרא", "יד,", "מט)", "וחטא", "את", "הבית", "ואיבעית", "אימא", "מהכא", "(תהלים", "נא,", "ט)", "תחטאני", "באזוב", "ואטהר"]
def context27ap8 : List String := ["רב", "יימר", "אמר", "אמר", "קרא", "(דברים", "יב,", "כא)", "וזבחת", "ממקום", "שזב", "חתהו", "מאי", "משמע", "דהאי", "חתהו", "לישנא", "דמתבר", "הוא", "דכתיב", "(דברים", "א,", "כא)", "אל", "תירא", "ואל", "תחת"]
def context27ap11 : List String := ["דבי", "ר'", "ישמעאל", "תנא", "ושחט", "אל", "תקרי", "ושחט", "אלא", "וסחט", "ממקום", "שסח", "חטהו"]
def context27ap9 : List String := ["ואימא", "מחוטמו", "זב", "על", "ידי", "חתוי", "בעינן", "והאי", "זב", "מאליו", "הוא", "ואימא", "מלבו", "ותו", "שהייה", "דרסה", "חלדה", "הגרמה", "ועיקור", "מנלן", "אלא", "גמרא", "שחיטה", "מן", "הצואר", "נמי", "גמרא"]
def words : List String := paragraph3 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph10 ++ paragraph12 ++ paragraph13

def teachers : List Person := [«rav-kahana-unspecified-bavli», «rav-yeimar», «rabbi-yishmael-b-elisha»]
def sources (received verse : Bool) := (received, verse)
def established (received verse : Bool) := (sources received verse).1 && (sources received verse).2

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context27ap4.drop 1).take 2 = ["רב", "כהנא"]) else
  if p = «rav-yeimar» then decide ((context27ap8.drop 0).take 2 = ["רב", "יימר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context27ap11.drop 2).take 1 = ["ישמעאל"]) else
  false

theorem order :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 2 = ["(כמ\"ש", "סימן)"]) ∧
    (teachers.Nodup ∧ teachers[0]? = some «rav-kahana-unspecified-bavli» ∧ teachers[1]? = some «rav-yeimar» ∧ teachers[2]? = some «rabbi-yishmael-b-elisha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem firstReading (received : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 2).take 2 = ["ואימא", "מזנבו"] ∧
     (words.drop 31).take 7 = ["אלא", "גמרא", "שחיטה", "מן", "הצואר", "נמי", "גמרא"] ∧
     (words.drop 41).take 3 = ["דלא", "לשוייה", "גיסטרא"]) ∧
    ((sources received true).1 = (sources received false).1 ∧ (sources received true).2 ≠ (sources received false).2) := by
  refine ⟨by decide, ?_⟩
  cases received <;> decide

theorem secondReading (received verse : Bool) :
    (inPassage «rav-yeimar» = true ∧
     (context27ap9.drop 0).take 2 = ["ואימא", "מחוטמו"] ∧
     (context27ap9.drop 22).take 5 = ["שחיטה", "מן", "הצואר", "נמי", "גמרא"] ∧
     (words.drop 44).take 6 = ["וקרא", "למאי", "אתא", "דלא", "לשוייה", "גיסטרא"]) ∧
    (established received true = received ∧ established false verse = false) := by
  refine ⟨by decide, ?_⟩
  cases received <;> cases verse <;> decide

theorem school (r v : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 50).take 2 = ["ואימא", "מלשונו"] ∧
     (words.drop 76).take 6 = ["וקרא", "למאי", "אתא", "דלא", "לשוייה", "גיסטרא"]) ∧
    ((established r v = false ↔ r = false ∨ v = false) ∧ (sources r v = sources v r ↔ r = v)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases v <;> decide

end Talmud.ThreeReadingsAndOneResidualRule
