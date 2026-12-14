import VerifiedTalmud.Catalog
/-! 137b:10–11. The first flag selects Shmuel’s view as reported by Rav Yehuda; false selects Rabbi Yoḥanan’s. The second records the refusal. The flags record whether both rulings address the same case and whether they differ. He holds that they address different cases. -/
namespace Talmud.GiftRefusedAloud
open Catalog

def paragraph10 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הכותב", "נכסיו", "לאחר", "ואמר", "הלה", "אי", "אפשי", "בהן", "קנה", "ואפילו", "עומד", "וצווח", "ורבי", "יוחנן", "אמר", "לא", "קנה"]
def paragraph11 : List String := ["אמר", "רבי", "אבא", "בר", "ממל", "ולא", "פליגי"]

def words : List String := paragraph10 ++ paragraph11
abbrev acquires (shmuelView refuses : Bool) := shmuelView || !refuses
abbrev dispute (sameCase rulingsDiffer : Bool) := sameCase && rulingsDiffer

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 24).take 3 = ["אבא", "בר", "ממל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 10).take 7 = ["אי", "אפשי", "בהן", "קנה", "ואפילו", "עומד", "וצווח"]) ∧
    (acquires true r = true ∧ (acquires false r = true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 27).take 2 = ["ולא", "פליגי"]) ∧
    (dispute false d = false ∧ (dispute true d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GiftRefusedAloud
