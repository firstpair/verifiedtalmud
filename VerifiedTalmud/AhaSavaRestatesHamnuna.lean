import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 106a:19. He answers Rav Ashi, who had rejected the report of Rav Gamda. Rav Ashi argued that Rav Hamnuna, a student of Rav, knew that Rav spoke of one who admitted. The flag marks that premise.  -/
namespace Talmud.AhaSavaRestatesHamnuna
open Catalog

def words : List String := ["אמר", "ליה", "רב", "אחא", "סבא", "לרב", "אשי", "רב", "המנונא", "הכי", "קא", "קשיא", "ליה"]

abbrev addressed (speaker : Person) : Option Person := if speaker = «rav-aha-sava» then some «rav-ashi» else none
abbrev difficultyStands (ravSpokeOfAdmission : Bool) := ravSpokeOfAdmission

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-sava» then decide ((words.drop 3).take 2 = ["אחא", "סבא"]) else
  if p = «rav-ashi» then decide ((words.drop 5).take 2 = ["לרב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-(i)» then decide ((words.drop 7).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase  :
    (participant «rav-hamnuna-(i)» = true) ∧
    ((inPassage «rav-aha-sava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["אמר", "ליה", "רב", "אחא", "סבא", "לרב", "אשי"]) ∧
    (addressed «rav-aha-sava» = some «rav-ashi»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (participant «rav-hamnuna-(i)» = true) ∧
    ((inPassage «rav-aha-sava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 6 = ["רב", "המנונא", "הכי", "קא", "קשיא", "ליה"]) ∧
    (difficultyStands a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AhaSavaRestatesHamnuna
