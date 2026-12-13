import VerifiedTalmud.Catalog
/-! 24a:5–6. Let the two propositions be permission to recite the Shema after turning away in the two settings. If the spouse case is permitted, inference to the other case can still fail exactly when that case is prohibited. The two possible directions of inference are jointly valid exactly when the cases have the same status. The objection questions the ordering of the cases. -/
namespace Talmud.ShmuelAndTheDirectionOfTheInference
open Catalog

def paragraph5 : List String := ["בעי", "מיניה", "רב", "יוסף", "בריה", "דרב", "נחוניא", "מרב", "יהודה", "שנים", "שישנים", "במטה", "אחת", "מהו", "שזה", "יחזיר", "פניו", "ויקרא", "ק\"ש", "וזה", "יחזיר", "פניו", "ויקרא", "ק\"ש", "א\"ל", "הכי", "אמר", "שמואל", "ואפילו", "אשתו", "עמו"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "יוסף", "אשתו", "ולא", "מיבעיא", "אחר", "אדרבה", "אשתו", "כגופו", "אחר", "לאו", "כגופו"]

def words : List String := paragraph5 ++ paragraph6
abbrev implies (a b : Bool) := a = true → b = true

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 2 = ["מרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 27).take 1 = ["שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 25).take 6 = ["הכי", "אמר", "שמואל", "ואפילו", "אשתו", "עמו"] ∧
     (words.drop 35).take 4 = ["אשתו", "ולא", "מיבעיא", "אחר"] ∧
     (words.drop 39).take 6 = ["אדרבה", "אשתו", "כגופו", "אחר", "לאו", "כגופו"]) ∧
    ((s = true ∧ ¬ implies s a) ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 3 = ["ואפילו", "אשתו", "עמו"] ∧
     (words.drop 39).take 6 = ["אדרבה", "אשתו", "כגופו", "אחר", "לאו", "כגופו"]) ∧
    ((implies a b ∧ implies b a) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShmuelAndTheDirectionOfTheInference
