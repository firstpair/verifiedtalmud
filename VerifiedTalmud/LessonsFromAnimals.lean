import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 100b:28–30. Count the cat, the ant, the dove and the rooster as one each. The flags record mating and prior appeasement. -/
namespace Talmud.LessonsFromAnimals
open Catalog

def paragraph28 : List String := ["דא\"ר", "חייא", "מאי", "דכתיב", "(איוב", "לה,", "יא)", "מלפנו", "מבהמות", "ארץ", "ומעוף", "השמים", "יחכמנו", "מלפנו", "מבהמות", "זו", "פרידה", "שכורעת", "ומשתנת", "מים", "ומעוף", "השמים", "יחכמנו", "זה", "תרנגול", "שמפייס", "ואחר", "כך", "בועל"]
def paragraph29 : List String := ["אמר", "רבי", "יוחנן", "אילמלא", "לא", "ניתנה", "תורה", "היינו", "למידין", "צניעות", "מחתול", "וגזל", "מנמלה", "ועריות", "מיונה", "דרך", "ארץ", "מתרנגול", "שמפייס", "ואחר", "כך", "בועל"]
def paragraph30 : List String := ["ומאי", "מפייס", "לה", "אמר", "רב", "יהודה", "אמר", "רב", "הכי", "קאמר", "לה", "זביננא", "ליך", "זיגא", "דמטו", "ליך", "עד", "כרעיך", "לבתר", "הכי", "אמר", "לה", "לישמטתיה", "לכרבלתיה", "דההוא", "תרנגולא", "אי", "אית", "ליה", "ולא", "זביננא", "ליך:"]

def words : List String := paragraph28 ++ paragraph29 ++ paragraph30
abbrev proper (mates appeasesFirst : Bool) := !mates || appeasesFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 4 = ["אמר", "רבי", "יוחנן", "אילמלא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 54).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 57).take 3 = ["אמר", "רב", "הכי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((paragraph28.drop 0).take 2 = ["דא\"ר", "חייא"]) else
  if p = «book-of-job» then decide ((paragraph28.drop 4).take 1 = ["(איוב"]) else
  false

theorem textualCase (a b c d : Nat) :
    (participant «rabbi-chiyya» = true ∧
     participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 9 = ["צניעות", "מחתול", "וגזל", "מנמלה", "ועריות", "מיונה", "דרך", "ארץ", "מתרנגול"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (participant «rabbi-chiyya» = true ∧
     participant «book-of-job» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 6 = ["זה", "תרנגול", "שמפייס", "ואחר", "כך", "בועל"]) ∧
    (proper true a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LessonsFromAnimals
