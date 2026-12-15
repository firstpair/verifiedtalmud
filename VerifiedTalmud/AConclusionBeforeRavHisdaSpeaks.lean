import VerifiedTalmud.Catalog
/-! 93a:16–17. True denotes allowing the required space. None records the unresolved state of the argument. Apply the default only to unresolved questions. The following speech formula introduces Rav Hisda’s next teaching and does not attribute the preceding conclusion to him. -/
namespace Talmud.AConclusionBeforeRavHisdaSpeaks
open Catalog

def paragraph16 : List String := ["והלכתא", "בעיין", "לקולא"]
def paragraph17 : List String := ["אמר", "רב", "חסדא"]

def words : List String := paragraph16 ++ paragraph17
abbrev space (settled : Option Bool) := settled.getD true

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["והלכתא", "בעיין", "לקולא"]) ∧
    (space none = true ∧ space none = space (some true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["והלכתא", "בעיין", "לקולא"] ∧
     (words.drop 3).take 3 = ["אמר", "רב", "חסדא"]) ∧
    (space (some b) = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AConclusionBeforeRavHisdaSpeaks
