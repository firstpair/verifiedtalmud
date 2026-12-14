import VerifiedTalmud.Catalog
/-! 59a:7. A true flag means the scratching is done through the garment. The second version, which concerns prayer, reverses the answer and is rejected in the text. It is not modeled. -/
namespace Talmud.ScratchingThroughGarment
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "מרבי", "חייא", "מהו", "לחוך", "אמר", "ליה", "אסור", "בבגדו", "מהו", "א\"ל", "מותר", "איכא", "דאמרי", "בעא", "מיניה", "בתפלה", "בבגדו", "מאי", "א\"ל", "אסור", "ולית", "הילכתא", "כוותיה:"]

abbrev permitted (garment : Bool) := garment

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["רב", "מרבי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 4).take 1 = ["חייא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 5).take 5 = ["מהו", "לחוך", "אמר", "ליה", "אסור"]) ∧
    (permitted g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 2 = ["בבגדו", "מהו"]) ∧
    (permitted a ≠ permitted b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ScratchingThroughGarment
