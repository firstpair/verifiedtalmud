import VerifiedTalmud.Catalog
/-! 32b:22, 32b:23. In Rav Pappa’s report of Rava, Rabbi Yosei bar Ḥanina’s exemption concerns unauthorized entry. If all admitted visitors count alike, the baraita’s exempt visitor is a counterexample. Hold permission and a fatal accident fixed. The answer relies on the apprentice’s deference after dismissal, even when he actually remained inside. -/
namespace Talmud.PermissionAndTheApprentice
open Catalog

def paragraph22 : List String := ["ומי", "חייב", "גלות", "והתניא", "הנכנס", "לחנותו", "של", "נפח", "ונתזה", "ניצוצות", "וטפחה", "לו", "על", "פניו", "ומת", "פטור", "ואפילו", "נכנס", "ברשות"]
def paragraph23 : List String := ["הכא", "במאי", "עסקינן", "בשוליא", "דנפחי", "שוליא", "דנפחי", "למקטלא", "קאי", "כשרבו", "מסרהב", "בו", "לצאת", "ואינו", "יוצא"]
def context32bp20 : List String := ["רב", "פפא", "משמיה", "דרבא", "מתני", "לה", "ארישא", "הנכנס", "לחנותו", "של", "נגר", "שלא", "ברשות", "ונתזה", "לו", "בקעת", "וטפחה", "לו", "על", "פניו", "ומת", "פטור", "אמר", "רבי", "יוסי", "בר", "חנינא", "חייב", "בארבעה", "דברים", "ופטור", "מגלות"]
def context32bp21 : List String := ["מאן", "דמתני", "לה", "אסיפא", "כ\"ש", "ארישא", "ומאן", "דמתני", "לה", "ארישא", "אבל", "אסיפא", "כיון", "דברשות", "חייב", "גלות"]
def context32bp24 : List String := ["ומשום", "דרבו", "מסרהב", "בו", "לצאת", "למיקטליה", "קאי", "כסבור", "יצא", "אי", "הכי", "אחר", "נמי"]
def context33ap1 : List String := ["אחר", "לית", "ליה", "אימתא", "דרביה", "האי", "אית", "ליה", "אימתא", "דרביה"]
def words : List String := paragraph22 ++ paragraph23

def exile (admitted apprentice dismissed : Bool) := admitted && !(apprentice && dismissed)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context32bp20.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((context32bp20.drop 2).take 2 = ["משמיה", "דרבא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context32bp20.drop 22).take 5 = ["אמר", "רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem challenge :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (context32bp21.drop 12).take 4 = ["כיון", "דברשות", "חייב", "גלות"] ∧
     (words.drop 14).take 5 = ["ומת", "פטור", "ואפילו", "נכנס", "ברשות"]) ∧
    (exile true false false = true ∧ exile false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem distinction (pupil urged : Bool) :
    ((context32bp24.drop 7).take 2 = ["כסבור", "יצא"] ∧
     (context33ap1.drop 5).take 5 = ["האי", "אית", "ליה", "אימתא", "דרביה"] ∧
     (words.drop 22).take 2 = ["בשוליא", "דנפחי"] ∧
     (words.drop 28).take 6 = ["כשרבו", "מסרהב", "בו", "לצאת", "ואינו", "יוצא"]) ∧
    ((exile true pupil urged = false ↔ pupil = true ∧ urged = true) ∧ exile true false urged = true) := by
  refine ⟨by decide, ?_⟩
  cases pupil <;> cases urged <;> decide

end Talmud.PermissionAndTheApprentice
