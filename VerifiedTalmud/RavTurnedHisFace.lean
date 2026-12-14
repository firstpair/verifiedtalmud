import VerifiedTalmud.Catalog
/-! 94a:2–3. The flag is whether he stated it explicitly. Turning his face away is read as disagreement. -/
namespace Talmud.RavTurnedHisFace
open Catalog

def paragraph2 : List String := ["והא", "דרב", "לאו", "בפירוש", "אתמר", "אלא", "מכללא", "אתמר", "דרב", "ושמואל", "הוו", "יתבי", "בההוא", "חצר", "נפל", "גודא", "דביני", "ביני", "אמר", "להו", "שמואל", "שקולו", "גלימא", "נגידו", "בה"]
def paragraph3 : List String := ["אהדרינהו", "רב", "לאפיה", "אמר", "להו", "שמואל", "אי", "קפיד", "אבא", "וקטרו", "בה"]

def words : List String := paragraph2 ++ paragraph3
abbrev inferred (statedExplicitly : Bool) := !statedExplicitly
abbrev agreed (turnedAway : Bool) := !turnedAway

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 25).take 3 = ["אהדרינהו", "רב", "לאפיה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 3 = ["אמר", "להו", "שמואל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 6 = ["לאו", "בפירוש", "אתמר", "אלא", "מכללא", "אתמר"]) ∧
    (inferred e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 3 = ["אהדרינהו", "רב", "לאפיה"]) ∧
    (agreed true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavTurnedHisFace
