import VerifiedTalmud.Catalog
/-! 19b:8–10. The first flag marks the path down to the ritual bath; the second the narrow passages near it. Only the first clause is precise. The second excludes the narrow passages, where vessels keep their impurity. -/
namespace Talmud.VesselsOnThePathToTheBath
open Catalog

def paragraph8 : List String := ["כלים", "תנינא", "דתנן", "כל", "הכלים", "הנמצאים", "בירושלים", "דרך", "ירידה", "לבית", "הטבילה", "טמאין", "הא", "דעלמא", "טהורין"]
def paragraph9 : List String := ["ולטעמיך", "אימא", "סיפא", "דרך", "עליה", "טהורין", "הא", "דעלמא", "טמאין"]
def paragraph10 : List String := ["אלא", "רישא", "דוקא", "וסיפא", "לאו", "דוקא", "ולאפוקי", "גזייתא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev presumedImpure (pathDown narrowPassage : Bool) : Bool := pathDown || narrowPassage

theorem textualCase (n : Bool) :
    ((words.drop 3).take 12 = ["כל", "הכלים", "הנמצאים", "בירושלים", "דרך", "ירידה", "לבית", "הטבילה", "טמאין", "הא", "דעלמא", "טהורין"]) ∧
    (presumedImpure true n = true ∧ presumedImpure false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    ((words.drop 24).take 8 = ["אלא", "רישא", "דוקא", "וסיפא", "לאו", "דוקא", "ולאפוקי", "גזייתא"]) ∧
    (presumedImpure false true = true ∧ presumedImpure false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselsOnThePathToTheBath
