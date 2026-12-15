import VerifiedTalmud.Catalog
/-! 64a:8–9. Rabbi Yoḥanan explains: libations, lest they be blackened by smoke; a bird burnt offering, lest the bird die in the smoke. The flags mark a libation and a bird. He starts at the southeast corner and goes to the northeast, northwest and southwest corners: four corners in all. -/
namespace Talmud.YochananOnSmokeAndTheCircuit
open Catalog

def paragraph8 : List String := ["כל", "העולים", "למזבח:", "מ\"ט", "אמר", "רבי", "יוחנן", "נסכים", "שמא", "יתעשנו", "ועולת", "העוף", "שמא", "תמות", "בעשן"]
def paragraph9 : List String := ["ורמינהו", "בא", "לו", "להקיף", "את", "המזבח", "מאין", "הוא", "מתחיל", "מקרן", "דרומית", "מזרחית", "מזרחית", "צפונית", "צפונית", "מערבית", "מערבית", "דרומית", "ונותנין", "לו", "יין", "לנסך"]

def words : List String := paragraph8 ++ paragraph9
abbrev turnsBack (p : Person) (libation bird : Bool) : Bool := decide (p = «rabbi-yochanan-b-napacha») && (libation || bird)
abbrev circuit : List String := ["southeast","northeast","northwest","southwest"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (l b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 8 = ["נסכים", "שמא", "יתעשנו", "ועולת", "העוף", "שמא", "תמות", "בעשן"]) ∧
    (turnsBack «rabbi-yochanan-b-napacha» l b = (l || b)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 9 = ["מקרן", "דרומית", "מזרחית", "מזרחית", "צפונית", "צפונית", "מערבית", "מערבית", "דרומית"]) ∧
    (circuit.length = 4 ∧ circuit.head? = some "southeast") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YochananOnSmokeAndTheCircuit
