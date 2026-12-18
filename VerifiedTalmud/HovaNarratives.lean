import VerifiedTalmud.CatalogAdditions
/-! Two reports about Hova. The comparison concerns the wording of the reports, without assuming that they describe a single event. -/
namespace Talmud.HovaNarratives
open Catalog

def naz : List String := ["אמר", "רב", "הונא", "המקיף", "את", "הקטן", "הרי", "הוא", "חייב", "א\"ל", "רב", "אדא", "בר", "אהבה", "לרב", "הונא", "ודידך", "מאן", "מגלח", "להון", "אמר", "ליה", "חובה", "תקברינון", "חובה", "לבניה", "כולהו", "שני", "דרב", "אדא", "בר", "אהבה", "לא", "אקיים", "ליה", "זרעא", "לרב", "הונא"]
def bk : List String := ["א\"ל", "דידן", "קא", "מינטרא", "להו", "חובה", "א\"ל", "חובה", "תקברינהו", "לבנה", "כולה", "שניה", "דרב", "אדא", "בר", "אהבה", "לא", "אקיים", "זרעא", "לרב", "הונא", "מחובה"]

def mentions (p : Person) (line : List String) :=
  if p = «hova-wife-of-rav-huna» then (List.range line.length).filter (fun i => line[i]? == some "חובה")
  else if p = «rav-huna» then (List.range line.length).filter (fun i => line[i]? == some "הונא")
  else []
def namesAdda (p : Person) (line : List String) (offset : Nat) : Bool :=
  decide (p = «rav-adda-bar-ahava-unspecified» ∧ (line.drop offset).take 4 = ["דרב","אדא","בר","אהבה"])

theorem haircut :
    namesAdda «rav-adda-bar-ahava-unspecified» naz 28 = true ∧
    mentions «rav-huna» naz = [2,15,37] ∧ mentions «hova-wife-of-rav-huna» naz = [22,24] ∧
    (naz.drop 17).take 6 = ["מאן","מגלח","להון","אמר","ליה","חובה"] := by decide
theorem sons :
    namesAdda «rav-adda-bar-ahava-unspecified» naz 28 = true ∧ mentions «rav-huna» naz = [2,15,37] ∧
    mentions «hova-wife-of-rav-huna» naz = [22,24] ∧ (naz.drop 23).take 3 = ["תקברינון","חובה","לבניה"] ∧
    naz.drop 32 = ["לא","אקיים","ליה","זרעא","לרב","הונא"] := by decide
theorem flock :
    namesAdda «rav-adda-bar-ahava-unspecified» bk 12 = true ∧
    mentions «hova-wife-of-rav-huna» bk = [5,7] ∧ mentions «rav-huna» bk = [20] ∧
    (bk.drop 2).take 4 = ["קא","מינטרא","להו","חובה"] ∧
    bk.drop 18 = ["זרעא","לרב","הונא","מחובה"] := by decide
theorem parallel :
    namesAdda «rav-adda-bar-ahava-unspecified» naz 28 = true ∧ namesAdda «rav-adda-bar-ahava-unspecified» bk 12 = true ∧ mentions «rav-huna» naz = [2,15,37] ∧
    (mentions «hova-wife-of-rav-huna» naz).length = (mentions «hova-wife-of-rav-huna» bk).length ∧
    (naz.drop 28).take 6 = (bk.drop 12).take 6 ∧
    (naz.drop 28).take 6 = ["דרב","אדא","בר","אהבה","לא","אקיים"] ∧
    (naz.drop 35).take 3 = (bk.drop 18).take 3 ∧
    naz.drop 38 = [] ∧ bk.drop 21 = ["מחובה"] := by decide

end Talmud.HovaNarratives
