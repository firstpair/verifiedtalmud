import VerifiedTalmud.Catalog
/-! 58a:18, 58a:19. Hold the type of bell fixed. The negative statement covers both attachment sites. The later answer recovers that result for a bell initially made without a clapper. Compare original functions before any subsequent conversion or loss of a part. With a functioning clapper the door and animal cases separate. -/
namespace Talmud.TwoDescriptionsOfAnAnimalBell
open Catalog

def paragraph18 : List String := ["אמר", "מר", "לא", "תצא", "בהמה", "לא", "בחותם", "שבצוארה", "ולא", "בחותם", "שבכסותה", "ולא", "בזוג", "שבצוארה", "ולא", "בזוג", "שבכסותה", "זה", "וזה", "אין", "מקבלין", "טומאה"]
def paragraph19 : List String := ["וזוג", "דבהמה", "אין", "מקבלין", "טומאה", "ורמינהו", "זוג", "של", "בהמה", "טמאה"]
def context58bp1 : List String := ["ושל", "דלת", "טהורה"]
def context58bp2 : List String := ["של", "דלת", "ועשאו", "לבהמה", "טמאה", "של", "בהמה", "ועשאו", "לדלת", "אף", "על", "פי", "שחיברו", "לדלת", "וקבעו", "במסמרים", "טמא", "שכל", "הכלים", "יורדין", "לידי", "טומאתן", "במחשבה", "ואין", "עולין", "מידי", "טומאתן", "אלא", "בשינוי", "מעשה"]
def context58bp3 : List String := ["לא", "קשיא", "הא", "דאית", "ליה", "עינבל", "הא", "דלית", "ליה", "עינבל"]
def words : List String := paragraph18 ++ paragraph19

def susceptible (animal clapper : Bool) := animal && clapper

theorem twoAttachments (c : Bool) :
    ((context58bp3.drop 2).take 8 = ["הא", "דאית", "ליה", "עינבל", "הא", "דלית", "ליה", "עינבל"] ∧
     (words.drop 11).take 6 = ["ולא", "בזוג", "שבצוארה", "ולא", "בזוג", "שבכסותה"] ∧
     (words.drop 17).take 5 = ["זה", "וזה", "אין", "מקבלין", "טומאה"]) ∧
    (susceptible true c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem doorOrAnimal (c : Bool) :
    ((context58bp1.drop 0).take 3 = ["ושל", "דלת", "טהורה"] ∧
     (context58bp2.drop 17).take 6 = ["שכל", "הכלים", "יורדין", "לידי", "טומאתן", "במחשבה"] ∧
     (context58bp3.drop 2).take 8 = ["הא", "דאית", "ליה", "עינבל", "הא", "דלית", "ליה", "עינבל"] ∧
     (words.drop 27).take 5 = ["ורמינהו", "זוג", "של", "בהמה", "טמאה"]) ∧
    (susceptible false c ≠ susceptible true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoDescriptionsOfAnAnimalBell
