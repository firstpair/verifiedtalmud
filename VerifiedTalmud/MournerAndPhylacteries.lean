import VerifiedTalmud.Catalog
/-! 15a:5–6. The flag says whether a mourner. Forbidden, as told to Ezekiel. -/
namespace Talmud.MournerAndPhylacteries
open Catalog

def paragraph5 : List String := ["מצורע", "מהו", "בעטיפת", "הראש", "ת\"ש", "(ויקרא", "יג,", "מה)", "ועל", "שפם", "יעטה", "מכלל", "שחייב", "בעטיפת", "הראש", "ש\"מ"]
def paragraph6 : List String := ["אבל", "אסור", "להניח", "תפילין", "מדקאמר", "ליה", "רחמנא", "ליחזקאל", "(יחזקאל", "כד,", "יז)", "פארך", "חבוש", "עליך", "מכלל", "דכ\"ע", "אסור"]

def words : List String := paragraph5 ++ paragraph6
abbrev tefillin3517 (mourner : Bool) : Bool := !mourner

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 23).take 1 = ["ליחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «ezekiel» = true ∧
     (words.drop 0).take 4 = ["מצורע", "מהו", "בעטיפת", "הראש"]) ∧
    (tefillin3517 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ezekiel» = true ∧
     (words.drop 16).take 4 = ["אבל", "אסור", "להניח", "תפילין"]) ∧
    (tefillin3517 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MournerAndPhylacteries
