import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:19–20. A slave bought for twenty pieces of silver was to rule only if he also knew seventy languages. The name Joseph is written with four letters; the verse cited spells it with five. -/
namespace Talmud.SeventyLanguagesAndALetter
open Catalog

def paragraph19 : List String := ["א\"ר", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "בשעה", "שאמר", "לו", "פרעה", "ליוסף", "(בראשית", "מא,", "מד)", "ובלעדיך", "לא", "ירים", "איש", "את", "ידו", "וגו'", "אמרו", "איצטגניני", "פרעה", "עבד", "שלקחו", "רבו", "בעשרים", "כסף", "תמשילהו", "עלינו", "אמר", "להן", "גנוני", "מלכות", "אני", "רואה", "בו"]
def paragraph20 : List String := ["אמרו", "לו", "א\"כ", "יהא", "יודע", "בשבעים", "לשון", "בא", "גבריאל", "ולימדו", "שבעים", "לשון", "לא", "הוה", "קגמר", "הוסיף", "לו", "אות", "אחת", "משמו", "של", "הקב\"ה", "ולמד", "שנאמר", "(תהלים", "פא,", "ו)", "עדות", "ביהוסף", "שמו", "בצאתו", "על", "ארץ", "מצרים", "(שפת", "לא", "ידעתי", "אשמע)", "ולמחר", "כל", "לישנא", "דאישתעי", "פרעה", "בהדיה", "אהדר", "ליה"]

def words : List String := paragraph19 ++ paragraph20
abbrev fitToRule (royalMarks seventyLanguages : Bool) := royalMarks && seventyLanguages

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «pharaoh» then decide ((words.drop 10).take 2 = ["פרעה", "ליוסף"]) else
  if p = «joseph» then decide ((words.drop 11).take 1 = ["ליוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «gabriel» then decide ((paragraph20.drop 8).take 1 = ["גבריאל"]) else
  false

theorem textualCase (r s : Bool) :
    (participant «gabriel» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 34).take 5 = ["גנוני", "מלכות", "אני", "רואה", "בו"] ∧
     (words.drop 42).take 4 = ["יהא", "יודע", "בשבעים", "לשון"]) ∧
    (fitToRule r s = true ↔ r = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (n : Nat) :
    (participant «gabriel» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 54).take 7 = ["הוסיף", "לו", "אות", "אחת", "משמו", "של", "הקב\"ה"]) ∧
    (n = 4 → n + 1 = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeventyLanguagesAndALetter
