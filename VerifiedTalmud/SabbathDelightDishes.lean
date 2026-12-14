import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 118b:1–2. The first flag marks the dishes listed by Rav Yehuda, son of Rav Shmuel bar Sheilat. The second marks a small thing prepared in honour of the Sabbath, as Rav Ḥiyya bar Ashi reports. Count one for each direction in the verse. The paragraph contrasts this unbounded inheritance with those of Abraham and Isaac. -/
namespace Talmud.SabbathDelightDishes
open Catalog

def paragraph1 : List String := ["נחלת", "יעקב", "אביך", "וגו'", "לא", "כאברהם", "שכתוב", "בו", "(בראשית", "יג,", "יז)", "קום", "התהלך", "בארץ", "לארכה", "וגו'", "ולא", "כיצחק", "שכתוב", "בו", "(בראשית", "כו,", "ג)", "כי", "לך", "ולזרעך", "אתן", "את", "כל", "הארצות", "האל", "אלא", "כיעקב", "שכתוב", "בו", "(בראשית", "כח,", "יד)", "ופרצת", "ימה", "וקדמה", "וצפונה", "ונגבה"]
def paragraph2 : List String := ["ר\"נ", "בר", "יצחק", "אמר", "ניצול", "משעבוד", "גליות", "כתיב", "הכא", "והרכבתיך", "על", "במתי", "ארץ", "וכתיב", "התם", "(דברים", "לג,", "כט)", "ואתה", "על", "במותימו", "תדרוך", "אמר", "רב", "יהודה", "אמר", "רב", "כל", "המענג", "את", "השבת", "נותנין", "לו", "משאלות", "לבו", "שנאמר", "(תהלים", "לז,", "ד)", "והתענג", "על", "ה'", "ויתן", "לך", "משאלות", "לבך", "עונג", "זה", "איני", "יודע", "מהו", "כשהוא", "אומר", "וקראת", "לשבת", "עונג", "הוי", "אומר", "זה", "עונג", "שבת", "במה", "מענגו", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמי'", "דרב", "אמר", "בתבשיל", "של", "תרדין", "ודגים", "גדולים", "וראשי", "שומין", "רב", "חייא", "בר", "אשי", "אמר", "רב", "אפי'", "דבר", "מועט", "ולכבוד", "שבת", "עשאו", "הרי", "זה", "עונג", "מאי", "היא", "א\"ר", "פפא", "כסא", "דהרסנא"]

def words : List String := paragraph1 ++ paragraph2
abbrev delight (festiveDishes smallForHonor : Bool) := festiveDishes || smallForHonor

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 5).take 1 = ["כאברהם"]) else
  if p = «isaac» then decide ((words.drop 17).take 1 = ["כיצחק"]) else
  if p = «jacob» then decide ((words.drop 32).take 1 = ["כיעקב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 65).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 68).take 3 = ["אמר", "רב", "כל"]) else
  if p = «rav-yehudah-b-rav-shmuel-b-shilat» then decide ((words.drop 107).take 6 = ["יהודה", "בריה", "דרב", "שמואל", "בר", "שילת"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 124).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav-pappa» then decide ((words.drop 141).take 1 = ["פפא"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 116).take 7 = ["בתבשיל", "של", "תרדין", "ודגים", "גדולים", "וראשי", "שומין"] ∧
     (words.drop 129).take 9 = ["אפי'", "דבר", "מועט", "ולכבוד", "שבת", "עשאו", "הרי", "זה", "עונג"]) ∧
    (delight f s = false ↔ f = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (w e n s : Nat) :
    (inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 38).take 5 = ["ופרצת", "ימה", "וקדמה", "וצפונה", "ונגבה"]) ∧
    (w = 1 → e = 1 → n = 1 → s = 1 → w + e + n + s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SabbathDelightDishes
