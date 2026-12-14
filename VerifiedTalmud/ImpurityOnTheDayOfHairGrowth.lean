import VerifiedTalmud.Catalog
/-! 14b:5–6. The first flag selects Rav’s view, the second that the days of hair growth are part of the same naziriteship. Rav: not even on Rabbi Yohanan’s view, since hair growth only completes the naziriteship. The flags are as above. Shmuel: it negates even on Reish Lakish’s view, since his ruling concerned two naziriteships and here there is one. Without one naziriteship it would not. -/
namespace Talmud.ImpurityOnTheDayOfHairGrowth
open Catalog

def paragraph5 : List String := ["נטמא", "ביום", "גידול", "שער", "רב", "אמר", "אינו", "סותר", "אפי'", "לר'", "יוחנן", "דאמר", "סותר", "הני", "מילי", "היכא", "דקאי", "בנזירות", "גידול", "שער", "מישלם", "נזירות", "הוא"]
def paragraph6 : List String := ["ושמואל", "אמר", "סותר", "אפי'", "לריש", "לקיש", "דאמר", "אין", "סותר", "התם", "שתי", "נזירות", "הכא", "חדא", "נזירותא"]

def words : List String := paragraph5 ++ paragraph6
abbrev negates (ravView oneNaziriteship : Bool) := !ravView && oneNaziriteship

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 4 = ["רב", "אמר", "אינו", "סותר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["יוחנן", "דאמר", "סותר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 23).take 3 = ["ושמואל", "אמר", "סותר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 27).take 3 = ["לריש", "לקיש", "דאמר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 5 = ["גידול", "שער", "מישלם", "נזירות", "הוא"]) ∧
    (negates true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 6 = ["התם", "שתי", "נזירות", "הכא", "חדא", "נזירותא"]) ∧
    (negates false true = true ∧ negates false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ImpurityOnTheDayOfHairGrowth
