import VerifiedTalmud.Catalog
/-! 21b:5. Rav Huna asks whether the original wish persists. The petitioner replies negatively and is released. Holding the original wish fixed, continued desire defeats this particular ground. Other bases for dissolution are outside the model. -/
namespace Talmud.HunasQuestionAboutTheVow
open Catalog

def words : List String := ["ההוא", "דאתא", "לקמיה", "דרב", "הונא", "אמר", "ליה", "ליבך", "עלך", "אמר", "ליה", "לא", "ושרייה"]

abbrev regretGround (originalWish remains : Bool) := originalWish && !remains

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 7).take 6 = ["ליבך", "עלך", "אמר", "ליה", "לא", "ושרייה"]) ∧
    (regretGround true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 4 = ["אמר", "ליה", "ליבך", "עלך"]) ∧
    (regretGround true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HunasQuestionAboutTheVow
