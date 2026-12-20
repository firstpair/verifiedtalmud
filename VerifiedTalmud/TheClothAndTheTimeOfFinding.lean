import VerifiedTalmud.Catalog
/-! 17b:18. Take the cited finding on his cloth as definite. On hers, finding the blood immediately has the same consequence, so the distinction between cloths matters only in the delayed case. The attachment about a provisional offering is assigned to Rabbi Eliezer. It supplements the delayed case without replacing either definite finding. -/
namespace Talmud.TheClothAndTheTimeOfFinding
open Catalog

def words : List String := ["איתיביה", "נמצא", "על", "שלו", "טמאין", "וחייבין", "בקרבן"]
def context17bp19 : List String := ["על", "שלה", "אתיום", "טמאין", "וחייבין", "בקרבן", "נמצא", "על", "שלה", "לאחר", "זמן", "טמאין", "מספק", "ופטורין", "מן", "הקרבן", "ותני", "עלה", "חייב", "משום", "אשם", "תלוי", "הא", "מני", "רבי", "אליעזר", "היא"]


def definite (his immediate : Bool) := his || immediate
def provisional (his immediate broad : Bool) := !his && !immediate && broad

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context17bp19.drop 24).take 3 = ["רבי", "אליעזר", "היא"]) else
  false

theorem comparison (i : Bool) :
    ((context17bp19.drop 0).take 6 = ["על", "שלה", "אתיום", "טמאין", "וחייבין", "בקרבן"] ∧
     (words.drop 1).take 6 = ["נמצא", "על", "שלו", "טמאין", "וחייבין", "בקרבן"]) ∧
    (definite true i ≠ definite false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem objection (h i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context17bp19.drop 6).take 7 = ["נמצא", "על", "שלה", "לאחר", "זמן", "טמאין", "מספק"] ∧
     (context17bp19.drop 18).take 4 = ["חייב", "משום", "אשם", "תלוי"] ∧
     (words.drop 0).take 4 = ["איתיביה", "נמצא", "על", "שלו"]) ∧
    (provisional h i true = !(definite h i) ∧ provisional h i false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

end Talmud.TheClothAndTheTimeOfFinding
