import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 63b:14–15. When he says they are of a specific kosher species, so he cannot evade. The first flag is naming the species; the second that the seller is a gentile. Shmuel’s father (avuha-di-shmuel). -/
namespace Talmud.NamedSpeciesOfKosherBird
open Catalog

def paragraph14 : List String := ["ודילמא", "דעוף", "טמא", "נינהו", "אמר", "אבוה", "דשמואל", "באומר", "של", "עוף", "פלוני", "טהור", "ולימא", "של", "עוף", "טהור", "אי", "הכי", "אית", "ליה", "לאישתמוטי"]
def paragraph15 : List String := ["ולבדוק", "בסימנין", "דתניא", "כסימני", "ביצים", "כך", "סמני", "דגים", "סימני", "דגים", "ס\"ד", "סנפיר", "וקשקשת", "אמר", "רחמנא", "אלא", "אימא", "כך", "סימני"]

def words : List String := paragraph14 ++ paragraph15
abbrev trusted (namesSpecies gentile : Bool) : Bool := namesSpecies || !gentile
abbrev speaker : Person := «avuha-di-shmuel»

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 5).take 2 = ["אבוה", "דשמואל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((paragraph14.drop 6).take 1 = ["דשמואל"]) else
  false

theorem textualCase (g : Bool) :
    (participant «shmuel-(amora)» = true) ∧
    ((inPassage «avuha-di-shmuel» = true ∧
     (words.drop 7).take 5 = ["באומר", "של", "עוף", "פלוני", "טהור"]) ∧
    (trusted true g = true ∧ trusted false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (participant «shmuel-(amora)» = true) ∧
    ((inPassage «avuha-di-shmuel» = true ∧
     (words.drop 4).take 3 = ["אמר", "אבוה", "דשמואל"]) ∧
    (speaker = «avuha-di-shmuel» ∧ trusted true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NamedSpeciesOfKosherBird
