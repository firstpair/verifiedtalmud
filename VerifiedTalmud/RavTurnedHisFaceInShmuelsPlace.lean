import VerifiedTalmud.Catalog
/-! 94a:6–7. The flags mark Rav holding it forbidden and his being in another authority’s place. It was Shmuel’s place, so he did not rule there. The flags mark his silence and his wish to avoid an impression. He turned away so that people would not say he holds like Shmuel and had retracted. -/
namespace Talmud.RavTurnedHisFaceInShmuelsPlace
open Catalog

def paragraph6 : List String := ["ורב", "אי", "סבירא", "ליה", "דאסיר", "לימא", "ליה", "אתריה", "דשמואל", "הוה"]
def paragraph7 : List String := ["אי", "הכי", "מאי", "טעמא", "אהדרינהו", "לאפיה", "דלא", "נימרו", "כשמואל", "סבירא", "ליה", "(והדר", "ביה", "משמעתיה):"]

def words : List String := paragraph6 ++ paragraph7
abbrev speaksOut (holdsForbidden othersPlace : Bool) := holdsForbidden && !othersPlace
abbrev turnsAway (silent avoidImpression : Bool) := silent && avoidImpression

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["דשמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["לימא", "ליה", "אתריה", "דשמואל", "הוה"]) ∧
    (speaksOut f true = false ∧ speaksOut true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 5 = ["דלא", "נימרו", "כשמואל", "סבירא", "ליה"]) ∧
    (turnsAway true true = true ∧ turnsAway s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavTurnedHisFaceInShmuelsPlace
