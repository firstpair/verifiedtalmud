import VerifiedTalmud.Catalog
/-! 16b:10–11. Rabbi Yishmael finds mixing in another verse. The Rabbis consider a reading in which proximity alone allows separate collection. The additional wording requires the blood and water to be mixed. Collection in another vessel would not by itself ensure this. -/
namespace Talmud.ProximityAndMixingInTheVessel
open Catalog

def paragraph10 : List String := ["ור'", "ישמעאל", "לערבן", "קרא", "אחרינא", "כתיב", "(ויקרא", "יד,", "ה)", "ושחט", "את", "הצפור", "האחת", "וגו'"]
def paragraph11 : List String := ["ורבנן", "אי", "מההוא", "הוה", "אמינא", "לישחטיה", "סמוך", "למנא", "ונינקטינהו", "לוורידין", "ולקבליה", "לדם", "במנא", "אחרינא", "קמ\"ל"]

def words : List String := paragraph10 ++ paragraph11
abbrev reading278 (near mixed : Bool) := near && mixed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["ור'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 6 = ["ור'", "ישמעאל", "לערבן", "קרא", "אחרינא", "כתיב"] ∧
     (words.drop 14).take 5 = ["ורבנן", "אי", "מההוא", "הוה", "אמינא"]) ∧
    (reading278 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 20).take 2 = ["סמוך", "למנא"] ∧
     (words.drop 24).take 5 = ["ולקבליה", "לדם", "במנא", "אחרינא", "קמ\"ל"]) ∧
    (reading278 true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ProximityAndMixingInTheVessel
