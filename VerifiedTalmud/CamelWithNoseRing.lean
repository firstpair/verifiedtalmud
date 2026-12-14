import VerifiedTalmud.Catalog
/-! 51b:12–13. The mishna pairs the camel with the bit and the female camel with the nose ring. The flags mark a camel and a bit; the question concerns the two pairings the mishna does not state. The first flag marks a restraint that guards the animal. The third marks a restraint beyond what the animal needs, and the second carries the undecided premise that such excess counts as a burden. -/
namespace Talmud.CamelWithNoseRing
open Catalog

def paragraph12 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מחליפין", "לפני", "רבי", "של", "זו", "בזו", "מהו"]
def paragraph13 : List String := ["נאקה", "באפסר", "לא", "תיבעי", "לך", "כיון", "דלא", "מינטרא", "ביה", "משאוי", "הוא", "כי", "תיבעי", "לך", "גמל", "בחטם", "מאי", "כיון", "דסגי", "ליה", "באפסר", "משאוי", "הוא", "או", "דילמא", "נטירותא", "יתירתא", "לא", "אמרי'", "משאוי", "הוא"]

def words : List String := paragraph12 ++ paragraph13
abbrev asMishna (camel bit : Bool) := camel == bit
abbrev burden (guards excessCounts excess : Bool) := !guards || (excess && excessCounts)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 3 = ["אמר", "שמואל", "מחליפין"]) else
  if p = «rabi» then decide ((words.drop 6).take 3 = ["לפני", "רבי", "של"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 7 = ["מחליפין", "לפני", "רבי", "של", "זו", "בזו", "מהו"]) ∧
    (asMishna c b = false ↔ c = !b) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (c e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 17).take 6 = ["כיון", "דלא", "מינטרא", "ביה", "משאוי", "הוא"] ∧
     (words.drop 35).take 5 = ["או", "דילמא", "נטירותא", "יתירתא", "לא"]) ∧
    (burden false c e = true ∧ (burden true c true = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.CamelWithNoseRing
