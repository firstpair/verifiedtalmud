import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 91b:2–3. The flags mark animals of the same species and inserting. “Holding” means inserting, so inserting is permitted only within a species. The flags mark a third animal of the same species in the pen and strictness because of the household’s licentiousness. By the law the pen would be allowed, but he ruled it forbidden for them. -/
namespace Talmud.ExilarchsPenOfThreeAnimals
open Catalog

def paragraph2 : List String := ["ומין", "במינו", "נמי", "אחיזה", "אין", "הכנסה", "לא", "מאי", "אחיזה", "הכנסה", "ואמאי", "קרי", "ליה", "אחיזה", "לישנא", "מעליא"]
def paragraph3 : List String := ["אמר", "רב", "אשי", "הא", "מילתא", "בעו", "מינאי", "דבי", "רב", "נחמיה", "ריש", "גלותא", "מהו", "להכניס", "מין", "ומינו", "ושאינו", "מינו", "לדיר", "כיון", "דאיכא", "מיניה", "בתר", "מיניה", "גריר", "או", "דלמא", "אפילו", "הכי", "לא", "ופשטי", "להו", "לאיסורא", "דלא", "כהלכתא", "משום", "פריצותא", "דעבדי"]

def words : List String := paragraph2 ++ paragraph3
abbrev permittedMating (sameSpecies inserting : Bool) := sameSpecies || !inserting
abbrev penAllowed (ownSpeciesPresent strictForLicentiousness : Bool) := ownSpeciesPresent && !strictForLicentiousness

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 17).take 2 = ["רב", "אשי"]) else
  if p = «rav-nehemya-the-exilarch» then decide ((words.drop 24).take 4 = ["רב", "נחמיה", "ריש", "גלותא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-nehemya-the-exilarch» = true ∧
     (words.drop 7).take 3 = ["מאי", "אחיזה", "הכנסה"]) ∧
    (permittedMating true i = true ∧ permittedMating false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-nehemya-the-exilarch» = true ∧
     (words.drop 46).take 3 = ["ופשטי", "להו", "לאיסורא"]) ∧
    (penAllowed true true = false ∧ penAllowed true false = true ∧ penAllowed false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ExilarchsPenOfThreeAnimals
