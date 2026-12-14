import VerifiedTalmud.Catalog
/-! 13a:2–3. The first flag marks a priest’s slave, who loses terumah. Set aside the second reason for now. Freedom costs any slave his Canaanite family, so the loss holds whoever the owner is. -/
namespace Talmud.SlaveLosesByFreedom
open Catalog

def paragraph2 : List String := ["שפיר", "קאמר", "להו", "אמר", "רבא", "היינו", "דקא", "מהדרי", "ליה", "במתני'", "מפני", "שהוא", "קנינו", "דאי", "בעי", "שקיל", "ארבעה", "זוזי", "מישראל", "ופסיל", "ליה", "כל", "היכא", "דאיתיה"]
def paragraph3 : List String := ["ולרבי", "מאיר", "תינח", "עבד", "כהן", "עבד", "ישראל", "מאי", "איכא", "למימר", "אמר", "רבי", "שמואל", "בר", "רב", "יצחק", "מפני", "שמפסידו", "משפחה", "כנענית"]

def words : List String := paragraph2 ++ paragraph3
abbrev loses (priestSlave canaaniteFamily : Bool) := priestSlave || canaaniteFamily

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 25).take 1 = ["מאיר"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 36).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 26).take 8 = ["תינח", "עבד", "כהן", "עבד", "ישראל", "מאי", "איכא", "למימר"]) ∧
    (loses p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 40).take 4 = ["מפני", "שמפסידו", "משפחה", "כנענית"]) ∧
    (loses p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SlaveLosesByFreedom
