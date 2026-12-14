import VerifiedTalmud.Catalog
/-! 64b:11. The first flag is bleeding when standing or sitting on the ground; the second is bleeding when sitting or resting on cushions. Bleeding only under strain shows that the wound has not healed. When bleeding does not follow the position, appearing or not on every surface alike, the blood is no longer ascribed to the wound. -/
namespace Talmud.StandingSeesSittingDoesNot
open Catalog

def words : List String := ["נחירה", "דקאמר", "רב", "היכי", "דמי", "אמר", "רב", "שמואל", "בר", "רב", "יצחק", "לדידי", "מפרשא", "לי", "מיניה", "דרב", "עומדת", "ורואה", "יושבת", "ואינה", "רואה", "בידוע", "שלא", "חיתה", "המכה", "על", "גבי", "קרקע", "ורואה", "על", "גבי", "כרים", "וכסתות", "ואינה", "רואה", "בידוע", "שלא", "חיתה", "המכה", "על", "גבי", "כולם", "ורואה", "ע\"ג", "כולם", "ואינה", "רואה", "בידוע", "שחיתה", "המכה"]

abbrev woundUnhealed (seesWhenStrained seesWhenResting : Bool) := seesWhenStrained && !seesWhenResting

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["דקאמר", "רב"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 7).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 16).take 5 = ["עומדת", "ורואה", "יושבת", "ואינה", "רואה"]) ∧
    (woundUnhealed true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 39).take 4 = ["על", "גבי", "כולם", "ורואה"]) ∧
    (woundUnhealed s s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StandingSeesSittingDoesNot
