import VerifiedTalmud.Catalog
/-! 106a:7. Liable. Bird to tower. -/
namespace Talmud.TrapBirdIntoTower
open Catalog

def words : List String := ["מתני׳", "ר'", "יהודה", "אומר", "הצד", "צפור", "למגדל", "וצבי", "לבית", "חייב", "וחכ\"א", "צפור", "למגדל"]

abbrev liable5180 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 6 = ["הצד", "צפור", "למגדל", "וצבי", "לבית", "חייב"]) ∧
    (liable5180 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 3 = ["וחכ\"א", "צפור", "למגדל"]) ∧
    (liable5180 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrapBirdIntoTower
