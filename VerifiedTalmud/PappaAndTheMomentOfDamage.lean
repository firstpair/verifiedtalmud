import VerifiedTalmud.Catalog
/-! 3b:5. For the two alternatives considered, harm during motion is classified as direct force and harm after rest as a pit. Equal classifications recover equal timing categories. Neither timing case supplies a derivative of fire, the category to which the discussion redirects Rav Pappa’s distinction. -/
namespace Talmud.PappaAndTheMomentOfDamage
open Catalog

def words : List String := ["אלא", "אכיחו", "וניעו", "היכי", "דמי", "אי", "בהדי", "דאזלי", "קמזקי", "כחו", "הוה", "אי", "בתר", "דנייח", "בין", "לרב", "בין", "לשמואל", "היינו", "בור", "אלא", "תולדה", "דמבעה", "כמבעה", "וכי", "קאמר", "רב", "פפא", "אתולדה", "דאש"]

inductive Ground where
 | force | pit | fire
 deriving DecidableEq
def kind (motion : Bool) := if motion then Ground.force else Ground.pit

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 15).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["לשמואל"]) else
  if p = «rav-pappa» then decide ((words.drop 26).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 6 = ["אי", "בהדי", "דאזלי", "קמזקי", "כחו", "הוה"] ∧
     (words.drop 11).take 9 = ["אי", "בתר", "דנייח", "בין", "לרב", "בין", "לשמואל", "היינו", "בור"]) ∧
    (kind a = kind b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 20).take 4 = ["אלא", "תולדה", "דמבעה", "כמבעה"] ∧
     (words.drop 24).take 6 = ["וכי", "קאמר", "רב", "פפא", "אתולדה", "דאש"]) ∧
    (kind a ≠ .fire ∧ (kind a ≠ .force ↔ kind a = .pit)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PappaAndTheMomentOfDamage
