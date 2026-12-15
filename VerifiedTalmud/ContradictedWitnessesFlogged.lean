import VerifiedTalmud.Catalog
/-! 74b:7–10. First flag: the witnesses were contradicted; second: they were later rendered conspiring witnesses. The statement says contradicted witnesses are flogged. The Amora is written ר"א; the English and the pairing with Rabbi Yoḥanan make him Rabbi Elazar, but he is left unnamed because the name appears only as an abbreviation. First flag: the Amora holds that contradicted and then refuted witnesses are killed; second: he says contradicted witnesses are flogged. A prohibition that warns of court-imposed death does not carry lashes, so both views cannot be held together; the one who flogs must say they are not killed, and the Gemara concludes so in 74b:10. -/
namespace Talmud.ContradictedWitnessesFlogged
open Catalog

def paragraph7 : List String := ["ובפלוגתא", "עדים", "שהוכחשו", "ולבסוף", "הוזמו", "ר'", "יוחנן", "ור\"א", "חד", "אמר", "נהרגין", "וחד", "אמר", "אין", "נהרגין"]
def paragraph8 : List String := ["תסתיים", "דר\"א", "הוא", "דאמר", "אין", "נהרגין", "דאמר", "ר\"א", "עדים", "שהוכחשו", "בנפש", "לוקין"]
def paragraph9 : List String := ["ואי", "ס\"ד", "ר\"א", "הוא", "דאמר", "נהרגין", "אמאי", "לוקין", "הוה", "ליה", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "וכל", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "אין", "לוקין", "עליו"]
def paragraph10 : List String := ["אלא", "לאו", "ש\"מ", "ר\"א", "הוא", "דאמר", "אין", "נהרגין", "תסתיים"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev flogged (contradicted conspiring : Bool) : Bool := contradicted && !conspiring
abbrev consistent (holdsKilled saysFlogged : Bool) : Bool := !(holdsKilled && saysFlogged)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 4 = ["עדים", "שהוכחשו", "בנפש", "לוקין"]) ∧
    (flogged true false = true ∧ flogged false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 2 = ["אמאי", "לוקין"]) ∧
    (consistent true true = false ∧ consistent false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ContradictedWitnessesFlogged
