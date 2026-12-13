import VerifiedTalmud.Catalog
/-! 38a:15. In the discussion of consoling Rav Shmuel bar Yehuda, Ulla takes the formula to imply willingness to act if action were possible. With the possibility granted, that conditional requires willingness. As a material conditional the implication is compatible with either intention when action is impossible. Ulla’s objection concerns the suggestion made by the words, beyond a bare statement of inability. -/
namespace Talmud.UllaAndTheWordsOfConsolation
open Catalog

def words : List String := ["רב", "שמואל", "בר", "יהודה", "שכיבא", "ליה", "ברתא", "אמרו", "ליה", "רבנן", "לעולא", "קום", "ניזל", "נינחמיה", "אמר", "להו", "מאי", "אית", "לי", "גבי", "נחמתא", "דבבלאי", "דגידופא", "הוא", "דאמרי", "מאי", "אפשר", "למיעבד", "הא", "אפשר", "למיעבד", "עבדי"]

def implied (possible wouldAct : Bool) := !possible || wouldAct

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 10).take 1 = ["לעולא"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 0).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 0).take 7 = ["רב", "שמואל", "בר", "יהודה", "שכיבא", "ליה", "ברתא"] ∧
     (words.drop 25).take 7 = ["מאי", "אפשר", "למיעבד", "הא", "אפשר", "למיעבד", "עבדי"]) ∧
    (implied true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 25).take 3 = ["מאי", "אפשר", "למיעבד"] ∧
     (words.drop 28).take 4 = ["הא", "אפשר", "למיעבד", "עבדי"]) ∧
    (implied false w = implied false (!w) ∧ implied true w ≠ implied true (!w)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.UllaAndTheWordsOfConsolation
