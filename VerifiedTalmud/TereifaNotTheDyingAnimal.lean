import VerifiedTalmud.Catalog
/-! 37b:2–3. The flag marks that the verse names the carcass separately. From this it infers that a tereifa is not the same as a dying animal. He suggests the word is needed for a carcass that was never a dying animal; the model shows only that the inference depends wholly on that word. -/
namespace Talmud.TereifaNotTheDyingAnimal
open Catalog

def paragraph2 : List String := ["אלא", "מדכתב", "רחמנא", "(ויקרא", "ז,", "כד)", "נבלה", "מכלל", "דטרפה", "לאו", "היינו", "מסוכנת"]
def paragraph3 : List String := ["מתקיף", "לה", "מר", "בר", "רב", "אשי", "ודלמא", "לעולם", "אימא", "לך", "היינו", "טרפה", "היינו", "מסוכנת", "ודקאמרת", "נבלה", "דכתב", "רחמנא", "ל\"ל", "להך", "נבלה", "דלא", "אתיא", "מכח", "מסוכנת", "והיכי", "דמי", "שעשאה", "גיסטרא", "התם", "נמי", "אי", "אפשר", "דלא", "הוי", "מסוכנת", "פורתא", "מקמי", "דליפסק", "לרובא"]

def words : List String := paragraph2 ++ paragraph3
abbrev distinct (verseWritesCarcass : Bool) := verseWritesCarcass

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 14).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 7).take 5 = ["מכלל", "דטרפה", "לאו", "היינו", "מסוכנת"]) ∧
    (distinct true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (v : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 31).take 6 = ["להך", "נבלה", "דלא", "אתיא", "מכח", "מסוכנת"]) ∧
    (distinct v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TereifaNotTheDyingAnimal
