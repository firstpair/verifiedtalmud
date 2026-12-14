import VerifiedTalmud.Catalog
/-! 32b:9–10. By the reasoning “since they were permitted for one impurity they are permitted for the other”, overriding the first impurity enoughWitnesses. The flags mark use of that reasoning and the overriding of each impurity. The corpse impurity was overridden but the impurity of the zav never was, so without the “since” reasoning both must be overridden. -/
namespace Talmud.ZavimWhoBecameImpureFromTheDead
open Catalog

def paragraph9 : List String := ["אמר", "רב", "יוסף", "קסבר", "עולא", "רובן", "זבים", "ונעשו", "טמאי", "מתים", "הואיל", "והותרו", "לטומאתן", "הותרו", "לזיבתן"]
def paragraph10 : List String := ["אמר", "ליה", "אביי", "מי", "דמי", "טומאה", "אישתראי", "זיבה", "לא", "אישתראי"]

def words : List String := paragraph9 ++ paragraph10
abbrev permits (byHoil firstOverridden secondOverridden : Bool) : Bool := if byHoil then firstOverridden else firstOverridden && secondOverridden

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «ulla» then decide ((words.drop 4).take 1 = ["עולא"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 5 = ["הואיל", "והותרו", "לטומאתן", "הותרו", "לזיבתן"]) ∧
    (permits true true s = true ∧ permits true false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 7 = ["מי", "דמי", "טומאה", "אישתראי", "זיבה", "לא", "אישתראי"]) ∧
    (permits false true false = false ∧ permits false f s = (f && s)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.ZavimWhoBecameImpureFromTheDead
