import VerifiedTalmud.Catalog
/-! 7a:4–5. Rav Yosef: with palm branches and bay branches, a temporary barrier; the baraita adds stones without clay. The flags mark branches and plastering with clay. Rav Ḥisda: the restriction is for a garden wall; a courtyard wall may be built as usual even on the intermediate days. The flags mark a courtyard wall and the intermediate days. -/
namespace Talmud.SealingTheGardenBreach
open Catalog

def paragraph4 : List String := ["ומקרין", "את", "הפירצה", "במועד:", "כיצד", "מקרין", "רב", "יוסף", "אמר", "בהוצא", "ודפנא"]
def paragraph5 : List String := ["במתניתא", "תנא", "צר", "בצרור", "ואינו", "טח", "בטיט", "אמר", "רב", "חסדא", "לא", "שנו", "אלא", "כותל", "הגינה", "אבל", "כותל", "החצר", "בונה", "כדרכו"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayClose (branches mortar : Bool) := branches && !mortar
abbrev buildNormally (courtyardWall festival : Bool) := courtyardWall || !festival

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 4 = ["רב", "יוסף", "אמר", "בהוצא"]) else
  if p = «rav-chisda» then decide ((words.drop 18).take 4 = ["אמר", "רב", "חסדא", "לא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 2 = ["בהוצא", "ודפנא"]) ∧
    (mayClose true m = !m ∧ mayClose false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 26).take 5 = ["אבל", "כותל", "החצר", "בונה", "כדרכו"]) ∧
    (buildNormally true f = true ∧ buildNormally false f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SealingTheGardenBreach
