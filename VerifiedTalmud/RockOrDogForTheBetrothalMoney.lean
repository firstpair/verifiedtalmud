import VerifiedTalmud.Catalog
/-! 8b:11–12. Only if the rock is hers; Rav Bivi asks about a rock owned by both, unresolved. The flags mark placing the money and her ownership of the rock. Only if the dog is hers; the case of a dog chasing her, asked by Rav Mari, stays unresolved. Rav Mari is left unnamed, as the catalog’s Rav Mari entries overlap. -/
namespace Talmud.RockOrDogForTheBetrothalMoney
open Catalog

def paragraph11 : List String := ["ת\"ר", "התקדשי", "לי", "במנה", "תנם", "על", "גבי", "סלע", "אינה", "מקודשת", "ואם", "היה", "סלע", "שלה", "מקודשת", "בעי", "רב", "ביבי", "סלע", "של", "שניהם", "מהו", "תיקו"]
def paragraph12 : List String := ["התקדשי", "לי", "בככר", "תנהו", "לכלב", "אינה", "מקודשת", "ואם", "היה", "כלב", "שלה", "מקודשת", "בעי", "רב", "מרי", "כלב", "רץ", "אחריה", "מהו"]

def words : List String := paragraph11 ++ paragraph12
abbrev betrothedRock (placedOnRock rockHers : Bool) : Bool := placedOnRock && rockHers
abbrev betrothedDog (givenToDog dogHers : Bool) : Bool := givenToDog && dogHers

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 15).take 3 = ["בעי", "רב", "ביבי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-bivi» = true ∧
     (words.drop 10).take 5 = ["ואם", "היה", "סלע", "שלה", "מקודשת"]) ∧
    (betrothedRock true true = true ∧ betrothedRock p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-bivi» = true ∧
     (words.drop 30).take 5 = ["ואם", "היה", "כלב", "שלה", "מקודשת"]) ∧
    (betrothedDog true true = true ∧ betrothedDog g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RockOrDogForTheBetrothalMoney
