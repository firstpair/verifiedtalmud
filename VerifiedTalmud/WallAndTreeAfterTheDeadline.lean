import VerifiedTalmud.Catalog
/-! 6b:4–5. The flags mark that a time was allotted and that the fall came after it ended. Pit is defined by commonplace damage and a duty to guard; the second flag marks the owner’s duty to guard. -/
namespace Talmud.WallAndTreeAfterTheDeadline
open Catalog

def paragraph4 : List String := ["רבינא", "אמר", "לאתויי", "הא", "דתנן", "הכותל", "והאילן", "שנפלו", "לרה\"ר", "והזיקו", "פטור", "מלשלם", "נתנו", "לו", "זמן", "לקוץ", "את", "האילן", "ולסתור", "את", "הכותל", "ונפלו", "בתוך", "הזמן", "והזיקו", "פטור", "לאחר", "הזמן", "חייב"]
def paragraph5 : List String := ["היכי", "דמי", "אי", "דאפקרה", "בין", "לרב", "בין", "לשמואל", "היינו", "בור", "מאי", "שנא", "בור", "דהזיקו", "מצוי", "ושמירתו", "עליך", "הני", "נמי", "הזיקן", "מצוי", "ושמירתן", "עליך"]

def words : List String := paragraph4 ++ paragraph5
abbrev liableForFall (timeAllotted fellAfter : Bool) := timeAllotted && fellAfter
abbrev likePit (damageCommon yoursToGuard : Bool) := damageCommon && yoursToGuard

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «rav» then decide ((words.drop 33).take 2 = ["בין", "לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 2 = ["בין", "לשמואל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 5 = ["ונפלו", "בתוך", "הזמן", "והזיקו", "פטור"]) ∧
    (liableForFall t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (g : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 46).take 6 = ["הני", "נמי", "הזיקן", "מצוי", "ושמירתן", "עליך"]) ∧
    (likePit true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.WallAndTreeAfterTheDeadline
