import VerifiedTalmud.Catalog
/-! 25a:12. The question depends on others and the answer on the person’s own decision. True denotes reliance on others. It returns to dependence on others, matching the question and differing from the answer. -/
namespace Talmud.AbayeOnWhoseDecisionControls
open Catalog

def words : List String := ["אמר", "אביי", "קא", "בעי", "מיניה", "תולה", "בדעת", "אחרים", "וקא", "פשיט", "ליה", "תולה", "בדעת", "עצמו", "והדר", "מותיב", "ליה", "תולה", "בדעת", "אחרים"]

abbrev othersDecide := [true,false,true]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 12 = ["קא", "בעי", "מיניה", "תולה", "בדעת", "אחרים", "וקא", "פשיט", "ליה", "תולה", "בדעת", "עצמו"]) ∧
    (othersDecide.take 2 = [true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 6 = ["והדר", "מותיב", "ליה", "תולה", "בדעת", "אחרים"]) ∧
    (othersDecide[2]? = othersDecide[0]? ∧ othersDecide[2]? ≠ othersDecide[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeOnWhoseDecisionControls
