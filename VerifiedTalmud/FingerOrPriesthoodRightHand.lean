import VerifiedTalmud.Catalog
/-! 24b:6–8. The flags mark a rite where the verse says finger and one where it says priest. Either one suffices. The flags mark a rite where finger or priest is written and a rite that is essential to atonement, as with the leper. Carrying limbs to the ramp says priest but is not essential, so the left hand is fit there. -/
namespace Talmud.FingerOrPriesthoodRightHand
open Catalog

def paragraph6 : List String := ["אלא", "אמר", "רבא", "או", "אצבע", "או", "כהונה"]
def paragraph7 : List String := ["א\"ל", "אביי", "הרי", "הולכת", "אברים", "לכבש", "דכתיב", "בהו", "כהונה", "דכתיב", "(ויקרא", "א,", "יג)", "והקריב", "הכהן", "את", "הכל", "[והקטיר]", "המזבחה", "ואמר", "מר", "זו", "הולכת", "אברים", "לכבש", "ותנן", "הרגל", "של", "ימין", "בשמאלו", "ובית", "עורה", "לחוץ"]
def paragraph8 : List String := ["[כי", "אמרינן]", "או", "אצבע", "או", "כהונה", "בדבר", "המעכב", "כפרה", "דומיא", "דמצורע"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev rightHandNeeded (finger priesthood : Bool) := finger || priesthood
abbrev limitedRule (mentioned essential : Bool) := mentioned && essential

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 8).take 2 = ["אביי", "הרי"]) else
  false

theorem textualCase (f p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["אלא", "אמר", "רבא", "או", "אצבע", "או", "כהונה"]) ∧
    (rightHandNeeded f p = false ↔ f = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence (m e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 46).take 5 = ["בדבר", "המעכב", "כפרה", "דומיא", "דמצורע"]) ∧
    (limitedRule m e = true ↔ m = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.FingerOrPriesthoodRightHand
