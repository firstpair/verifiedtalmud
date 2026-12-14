import VerifiedTalmud.Catalog
/-! 96b:9–10. The first flag selects Rav Huna’s ruling; the second marks roasting rather than cooking. Shmuel limits the mishna to cooking. Rav Huna forbids even the tip of the ear of a kid roasted in its forbidden fat, so the outer meat is not permitted on his view. -/
namespace Talmud.RoastedThighAndTheSinew
open Catalog

def paragraph9 : List String := ["גמ׳", "אמר", "שמואל", "לא", "שנו", "אלא", "שנתבשל", "בה", "אבל", "נצלה", "בה", "קולף", "ואוכל", "עד", "שמגיע", "לגיד"]
def paragraph10 : List String := ["איני", "והאמר", "רב", "הונא", "גדי", "שצלאו", "בחלבו", "אסור", "לאכול", "אפילו", "מראש", "אזנו"]

def words : List String := paragraph9 ++ paragraph10
abbrev eatOuter (huna roasted : Bool) : Bool := roasted && !huna

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rav-huna» then decide ((words.drop 19).take 1 = ["הונא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 11).take 5 = ["קולף", "ואוכל", "עד", "שמגיע", "לגיד"]) ∧
    (eatOuter false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 23).take 5 = ["אסור", "לאכול", "אפילו", "מראש", "אזנו"]) ∧
    (eatOuter true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RoastedThighAndTheSinew
