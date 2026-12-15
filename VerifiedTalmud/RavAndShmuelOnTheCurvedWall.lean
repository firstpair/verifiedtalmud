import VerifiedTalmud.Catalog
/-! 17a:8. Both Rav and Shmuel say the mishna relies on the principle of a curved wall. The first flag is that the roofing counts as a curved wall; the second that it lies within four cubits of the wall. Both Rav and Shmuel (the Amora) said it. -/
namespace Talmud.RavAndShmuelOnTheCurvedWall
open Catalog

def words : List String := ["ואמרו", "לי", "בר", "מינה", "דההיא", "דרב", "ושמואל", "אמרי", "תרוייהו", "משום", "דופן", "עקומה", "נגעו", "בה"]

abbrev fitByCurvedWall (curvedWall withinFour : Bool) : Bool := curvedWall && withinFour
abbrev bothSaid : List Person := [«rav», «shmuel-(amora)»]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["ושמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 5 = ["משום", "דופן", "עקומה", "נגעו", "בה"]) ∧
    (fitByCurvedWall true true = true ∧ fitByCurvedWall c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["דרב", "ושמואל", "אמרי", "תרוייהו"]) ∧
    (bothSaid = [«rav», «shmuel-(amora)»] ∧ bothSaid.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAndShmuelOnTheCurvedWall
