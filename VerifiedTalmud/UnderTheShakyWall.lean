import VerifiedTalmud.Catalog
/-! 21a:2. Count Ilfa and Rabbi Yoḥanan. The flags record that the wall was shaky and that they sat under it. -/
namespace Talmud.UnderTheShakyWall
open Catalog

def words : List String := ["אילפא", "ור'", "יוחנן", "הוו", "גרסי", "באורייתא", "דחיקא", "להו", "מילתא", "טובא", "אמרי", "ניקום", "וניזיל", "וניעבד", "עיסקא", "ונקיים", "בנפשין", "(דברים", "טו,", "ד)", "אפס", "כי", "לא", "יהיה", "בך", "אביון", "אזלו", "אותבי", "תותי", "גודא", "רעיעא", "הוו", "קא", "כרכי", "ריפתא", "אתו", "תרי", "מלאכי", "השרת"]

abbrev danger (wallShaky sitsUnder : Bool) := wallShaky && sitsUnder

def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((words.drop 0).take 1 = ["אילפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 4 = ["ור'", "יוחנן", "הוו", "גרסי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «ilfa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 4 = ["ניקום", "וניזיל", "וניעבד", "עיסקא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «ilfa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 3 = ["תותי", "גודא", "רעיעא"]) ∧
    (danger true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.UnderTheShakyWall
