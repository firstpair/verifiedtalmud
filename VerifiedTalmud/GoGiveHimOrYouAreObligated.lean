import VerifiedTalmud.Catalog
/-! 106b:13–14. The first flag marks the ruling “go, give it to him,” the second that he slaughtered or sold the animal. After that ruling he is a robber, who does not pay fourfold or fivefold. Then the matter is not concluded and he is still a thief: the first flag false and the second true give liability. -/
namespace Talmud.GoGiveHimOrYouAreObligated
open Catalog

def paragraph13 : List String := ["ולישני", "ליה", "כגון", "שעמד", "בדין", "ואמרו", "לו", "צא", "תן", "לו", "דהא", "אמר", "רבא", "צא", "תן", "לו", "טבח", "ומכר", "פטור", "מאי", "טעמא", "כיון", "דפסקיה", "למילתיה", "וטבח", "ומכר", "הוי", "גזלן", "וגזלן", "לא", "משלם", "תשלומי", "ארבעה", "וחמשה"]
def paragraph14 : List String := ["חייב", "אתה", "ליתן", "לו", "וטבח", "ומכר", "חייב", "מאי", "טעמא", "כל", "כמה", "דלא", "פסיקא", "ליה", "מילתא", "אכתי", "גנב", "הוא"]

def words : List String := paragraph13 ++ paragraph14
abbrev paysFourOrFive (toldGoGive slaughteredOrSold : Bool) := slaughteredOrSold && !toldGoGive

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 3 = ["דהא", "אמר", "רבא"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["צא", "תן", "לו", "טבח", "ומכר", "פטור"]) ∧
    (paysFourOrFive true s = false ∧ paysFourOrFive t false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 34).take 7 = ["חייב", "אתה", "ליתן", "לו", "וטבח", "ומכר", "חייב"]) ∧
    (paysFourOrFive false true = true ∧ paysFourOrFive true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoGiveHimOrYouAreObligated
