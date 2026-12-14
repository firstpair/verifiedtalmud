import VerifiedTalmud.Catalog
/-! 22b:3–4. It is juxtaposed with blood in the verse. The first flag is coming from a living animal; the second blood with which life goes out. Blood is likened to a limb from the living: as that is forbidden, so is blood from the living, namely bloodletting blood with which life goes out. -/
namespace Talmud.BloodletBloodLikeALimb
open Catalog

def paragraph3 : List String := ["שאני", "אבר", "מן", "החי", "דאיתקש", "לדם", "דכתיב", "(דברים", "יב,", "כג)", "רק", "חזק", "לבלתי", "אכול", "הדם", "כי", "הדם", "הוא", "הנפש"]
def paragraph4 : List String := ["ולחזקיה", "למאי", "הלכתא", "איתקש", "אבר", "מן", "החי", "לדם", "אמר", "לך", "דם", "הוא", "דאיתקש", "לאבר", "מן", "החי", "מה", "אבר", "מן", "החי", "אסור", "אף", "דם", "מן", "החי", "אסור", "ואי", "זה", "זה", "דם", "הקזה", "שהנפש", "יוצאה", "בו"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbiddenLikeLimb (fromLiving lifeBlood : Bool) := fromLiving && lifeBlood

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 19).take 3 = ["ולחזקיה", "למאי", "הלכתא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 6 = ["שאני", "אבר", "מן", "החי", "דאיתקש", "לדם"]) ∧
    (forbiddenLikeLimb true true = true ∧ forbiddenLikeLimb false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 45).take 8 = ["ואי", "זה", "זה", "דם", "הקזה", "שהנפש", "יוצאה", "בו"]) ∧
    (forbiddenLikeLimb f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BloodletBloodLikeALimb
