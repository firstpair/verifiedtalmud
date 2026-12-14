import VerifiedTalmud.Catalog
/-! 101b:16. Rav Yehuda asks him to join so that there will be five for publicity. A true flag marks a convert. He applies the teaching to himself. -/
namespace Talmud.ConvertJoiningFive
open Catalog

def words : List String := ["רב", "שמואל", "בר", "יהודה", "הוה", "קאי", "קמיה", "דרב", "יהודה", "אמר", "ליה", "סק", "תא", "לזירזא", "דקני", "לאצטרופי", "בי", "חמשה", "לפרסומי", "מילתא", "אמר", "ליה", "תנינא", "בישראל", "בב\"ד", "ישראל", "ולא", "בב\"ד", "של", "גרים", "ואנא", "גר", "אנא"]

abbrev eligible (convert : Bool) := !convert

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (present : Nat) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 3 = ["לאצטרופי", "בי", "חמשה"]) ∧
    (present + 1 = 5 → present = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 30).take 3 = ["ואנא", "גר", "אנא"]) ∧
    (eligible c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConvertJoiningFive
