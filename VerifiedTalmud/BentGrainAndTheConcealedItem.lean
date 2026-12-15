import VerifiedTalmud.Catalog
/-! 56a:2–3. The first flag marks that an ordinary wind would carry the fire to the grain, the second that he bent it. With an ordinary wind he would be liable even in a human court, so the baraita must speak of an unusual wind. The first flag marks that the fire reached the grain, the second that the grain was concealed. Rav Ashi says the baraita speaks of covering the grain so that it became concealed in the fire, and one who burns a concealed item is exempt in a human court. -/
namespace Talmud.BentGrainAndTheConcealedItem
open Catalog

def paragraph2 : List String := ["אמר", "מר", "הכופף", "קמתו", "של", "חבירו", "בפני", "הדליקה", "היכי", "דמי", "אילימא", "דמטיא", "ליה", "ברוח", "מצויה", "בדיני", "אדם", "נמי", "נחייב", "אלא", "דמטיא", "ברוח", "שאינה", "מצויה"]
def paragraph3 : List String := ["ורב", "אשי", "אמר", "טמון", "אתמר", "משום", "דשויה", "טמון", "באש:"]

def words : List String := paragraph2 ++ paragraph3
abbrev humanCourtLiable (ordinaryWind bent : Bool) := ordinaryWind && bent
abbrev liableForBurned (fireReached concealed : Bool) := fireReached && !concealed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 24).take 2 = ["ורב", "אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 9 = ["אילימא", "דמטיא", "ליה", "ברוח", "מצויה", "בדיני", "אדם", "נמי", "נחייב"]) ∧
    (humanCourtLiable true true = true ∧ humanCourtLiable false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 27).take 6 = ["טמון", "אתמר", "משום", "דשויה", "טמון", "באש:"]) ∧
    (liableForBurned true true = false ∧ liableForBurned true false = true ∧ liableForBurned false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BentGrainAndTheConcealedItem
