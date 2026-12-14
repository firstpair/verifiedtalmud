import VerifiedTalmud.Catalog
/-! 32b:10–11. The first flag marks a mezuza placed in the doorway, the second one hung on a stick. A mezuza on a stick was only a reminder. Within the airspace of the entrance, so only a mezuza in the doorway fulfills the mitzva. -/
namespace Talmud.MezuzaInsideTheDoorway
open Catalog

def paragraph10 : List String := ["של", "בית", "מונבז", "המלך", "היו", "עושין", "בפונדקותיהן", "כן", "זכר", "למזוזה"]
def paragraph11 : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "מצוה", "להניחה", "בתוך", "חללו", "של", "פתח", "פשיטא", "בשעריך", "אמר", "רחמנא", "ס\"ד", "אמינא", "הואיל", "ואמר", "רבא", "מצוה", "להניחה"]

def words : List String := paragraph10 ++ paragraph11
abbrev fulfills (inDoorway onStick : Bool) : Bool := inDoorway && !onStick

def inPassage (p : Person) : Bool :=
  if p = «munbaz» then decide ((words.drop 1).take 3 = ["בית", "מונבז", "המלך"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 5 = ["ואמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 3 = ["אמר", "שמואל", "מצוה"]) else
  if p = «rava» then decide ((words.drop 28).take 3 = ["ואמר", "רבא", "מצוה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «munbaz» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["עושין", "בפונדקותיהן", "כן", "זכר", "למזוזה"]) ∧
    (fulfills d true = false ∧ fulfills d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d s : Bool) :
    (inPassage «munbaz» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 6 = ["מצוה", "להניחה", "בתוך", "חללו", "של", "פתח"]) ∧
    (fulfills true false = true ∧ (fulfills d s = true → d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.MezuzaInsideTheDoorway
