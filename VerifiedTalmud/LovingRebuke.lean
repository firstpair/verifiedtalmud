import VerifiedTalmud.Catalog
/-! 28a:2–4. Count pleasantness, goodness and blessing as one each. The flags record that he rebukes another and does so for the sake of Heaven. -/
namespace Talmud.LovingRebuke
open Catalog

def paragraph2 : List String := ["א\"ר", "חייא", "בר", "אבא", "כי", "מטי", "רבי", "יוחנן", "בהא", "מתניתא", "אמר", "הכי", "אשריהם", "לראשונים", "שאפילו", "על", "אונס", "שינה", "עושין", "דין", "שלא", "על", "אונס", "שינה", "על", "אחת", "כמה", "וכמה"]
def paragraph3 : List String := ["תניא", "רבי", "אומר", "איזו", "היא", "דרך", "ישרה", "שיבור", "לו", "האדם", "יאהב", "את", "התוכחות", "שכל", "זמן", "שתוכחות", "בעולם", "נחת", "רוח", "באה", "לעולם", "טובה", "וברכה", "באין", "לעולם", "ורעה", "מסתלקת", "מן", "העולם", "שנאמר", "(משלי", "כד,", "כה)", "ולמוכיחים", "ינעם", "ועליהם", "תבא", "ברכת", "טוב", "ויש", "אומרים", "יחזיק", "באמונה", "יתירה", "שנאמר", "(תהלים", "קא,", "ו)", "עיני", "בנאמני", "ארץ", "לשבת", "עמדי", "וגו'"]
def paragraph4 : List String := ["אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "כל", "המוכיח", "את", "חבירו", "לשם", "שמים", "זוכה", "לחלקו", "של", "הקדוש", "ברוך", "הוא", "שנאמר", "(משלי", "כח,", "כג)", "מוכיח", "אדם", "אחרי", "ולא", "עוד", "אלא", "שמושכין", "עליו", "חוט", "של", "חסד", "שנאמר", "(משלי", "כח,", "כג)", "חן", "ימצא", "ממחליק", "לשון:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev merits (rebukes forHeaven : Bool) := rebukes && forHeaven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 5 = ["חייא", "בר", "אבא", "כי", "מטי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 4 = ["כי", "מטי", "רבי", "יוחנן"]) else
  if p = «rabi» then decide ((words.drop 28).take 4 = ["תניא", "רבי", "אומר", "איזו"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 82).take 5 = ["אמר", "רבי", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 89).take 3 = ["יונתן", "כל", "המוכיח"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     (words.drop 45).take 8 = ["נחת", "רוח", "באה", "לעולם", "טובה", "וברכה", "באין", "לעולם"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r h : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     (words.drop 90).take 12 = ["כל", "המוכיח", "את", "חבירו", "לשם", "שמים", "זוכה", "לחלקו", "של", "הקדוש", "ברוך", "הוא"]) ∧
    (merits r h = true ↔ r = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

end Talmud.LovingRebuke
