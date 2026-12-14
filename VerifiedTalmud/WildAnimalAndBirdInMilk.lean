import VerifiedTalmud.Catalog
/-! 116a:9. The first flag says the animal is domesticated, the second that it is kosher. The three mentions of “kid” exclude the wild animal, the bird and the non-kosher animal from the Torah prohibition. Those mentions were already used for Shmuel’s teachings; Rabbi Akiva’s rule still leaves only the domesticated kosher animal under the prohibition. Shmuel is not named, since he appears only in the compound לכדשמואל. -/
namespace Talmud.WildAnimalAndBirdInMilk
open Catalog

def words : List String := ["רבי", "עקיבא", "אומר", "חיה", "ועוף", "וכו':", "הני", "הא", "אפקינהו", "לכדשמואל"]

abbrev torahProhibited (domesticated kosher : Bool) : Bool := domesticated && kosher

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["רבי", "עקיבא", "אומר", "חיה", "ועוף"]) ∧
    (torahProhibited false true = false ∧ torahProhibited true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 4 = ["הני", "הא", "אפקינהו", "לכדשמואל"]) ∧
    (torahProhibited a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WildAnimalAndBirdInMilk
