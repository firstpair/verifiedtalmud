import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 85b:19. A maneh is one hundred dinars. The visitor is called the son of Bonyas. Count the son of Bonyas and the other man who came after him. -/
namespace Talmud.SonOfBonyasBeforeRabbi
open Catalog

def words : List String := ["בן", "בונייס", "אתא", "לקמיה", "דרבי", "אמר", "להו", "פנו", "מקום", "לבן", "מאה", "מנה", "אתא", "איניש", "אחרינא", "אמר", "להו"]

def inPassage (p : Person) : Bool :=
  if p = «bonyas» then decide ((words.drop 1).take 1 = ["בונייס"]) else
  if p = «rabi» then decide ((words.drop 4).take 1 = ["דרבי"]) else
  false

theorem textualCase (maneh wealth : Nat) :
    (inPassage «bonyas» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 7).take 5 = ["פנו", "מקום", "לבן", "מאה", "מנה"]) ∧
    (maneh = 100 → wealth = 100 * maneh → wealth = 10000) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (first other : Nat) :
    (inPassage «bonyas» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 12).take 5 = ["אתא", "איניש", "אחרינא", "אמר", "להו"]) ∧
    (first = 1 → other = 1 → first + other = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SonOfBonyasBeforeRabbi
