import VerifiedTalmud.Catalog
/-! 75a:6–7. The first flag marks reliance on the word “eat” and the second treating that word as a euphemism. Rav and Shmuel divide over the two readings. It takes the word as a euphemism, which removes the support for actual fish. -/
namespace Talmud.FishEatenFreely
open Catalog

def paragraph6 : List String := ["(במדבר", "יא,", "ה)", "זכרנו", "את", "הדגה", "אשר", "נאכל", "במצרים", "חנם", "רב", "ושמואל", "חד", "אמר", "דגים", "וחד", "אמר", "עריות", "מאן", "דאמר", "דגים", "דכתיב", "נאכל", "ומאן", "דאמר", "עריות", "דכתיב", "חנם"]
def paragraph7 : List String := ["ולמאן", "דאמר", "עריות", "הא", "כתיב", "נאכל", "לישנא", "מעליא", "נקט", "דכתיב", "(משלי", "ל,", "כ)", "אכלה", "ומחתה", "פיה", "ואמרה", "לא", "פעלתי", "און", "ולמאן", "דאמר", "דגים", "מאי", "חנם", "דהוו", "מייתין", "להו", "מהפקירא", "דאמר", "מר", "כשהיו", "ישראל", "שואבין", "מים", "הקב\"ה", "מזמין", "להם", "בתוך", "המים", "דגים", "קטנים", "בכדיהן"]

def words : List String := paragraph6 ++ paragraph7
abbrev fishReading (wordEaten euphemism : Bool) := wordEaten && !euphemism

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["ושמואל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 10 = ["מאן", "דאמר", "דגים", "דכתיב", "נאכל", "ומאן", "דאמר", "עריות", "דכתיב", "חנם"]) ∧
    (fishReading true false = true ∧ fishReading false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 3 = ["לישנא", "מעליא", "נקט"]) ∧
    (fishReading true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FishEatenFreely
