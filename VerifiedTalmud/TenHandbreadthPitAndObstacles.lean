import VerifiedTalmud.Catalog
/-! 3a:19–22. The Sages hold that a pit ten handbreadths deep kills while nine damages but does not kill. The model makes liability for death depend on a depth of ten; for damage any depth counts, which simplifies the passage. The first flag says the owner declared them ownerless, the second that the item is a stone, knife or load left in the public domain. Then by both Rav and Shmuel they are simply a pit. -/
namespace Talmud.TenHandbreadthPitAndObstacles
open Catalog

def paragraph19 : List String := ["הא", "לא", "קשיא", "(שמות", "כא,", "לד)", "והמת", "יהיה", "לו", "אמר", "רחמנא", "וקים", "להו", "לרבנן", "י'", "עבדן", "מיתה", "ט'", "נזיקין", "עבדי", "מיתה", "לא", "עבדי"]
def paragraph20 : List String := ["סוף", "סוף", "זה", "אב", "למיתה", "וזה", "אב", "לנזקין"]
def paragraph21 : List String := ["אלא", "אאבנו", "סכינו", "ומשאו", "שהניחן", "ברשות", "הרבים", "והזיקו"]
def paragraph22 : List String := ["היכי", "דמי", "אי", "דאפקרינהו", "בין", "לרב", "ובין", "לשמואל", "היינו", "בור"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev pitLiable (depth : Nat) (died : Bool) : Bool := if died then decide (10 ≤ depth) else decide (1 ≤ depth)
abbrev isPit (ownerless obstacle : Bool) : Bool := ownerless && obstacle

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 43).take 2 = ["בין", "לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 45).take 2 = ["ובין", "לשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 3 = ["וקים", "להו", "לרבנן"]) ∧
    (pitLiable 10 true = true ∧ pitLiable 9 true = false ∧ pitLiable 9 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 43).take 6 = ["בין", "לרב", "ובין", "לשמואל", "היינו", "בור"]) ∧
    (isPit true true = true ∧ isPit false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TenHandbreadthPitAndObstacles
