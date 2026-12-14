import VerifiedTalmud.Catalog
/-! 98b:11. A true flag means the ox ran and fell. The proverb describes replacement after a fall. The model does not interpret its application. -/
namespace Talmud.OxFallsHorseStall
open Catalog

def words : List String := ["אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "רהיט", "ונפל", "תורא", "ואזיל", "ושדי", "ליה", "סוסיא", "באורייה"]

abbrev horseInStall (oxFell : Bool) := oxFell

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 5 = ["ואזיל", "ושדי", "ליה", "סוסיא", "באורייה"]) ∧
    (horseInStall f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 3 = ["רהיט", "ונפל", "תורא"]) ∧
    (horseInStall a ≠ horseInStall b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OxFallsHorseStall
