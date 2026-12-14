import VerifiedTalmud.Catalog
/-! 82b:14–15. Two thirds of a loaf, three loaves to the kav. In units of an eighteenth of a kav, a loaf is 6 and two thirds of it is 4. Rabbi Yoḥanan ben Beroka sets it by a loaf bought for a pundeyon. Half of it is the measure for a house with leprosy, a quarter for disqualifying the body: 2 and 1 units. -/
namespace Talmud.TwoMealsOfBread
open Catalog

def paragraph14 : List String := ["ר'", "יוחנן", "בן", "ברוקה", "אומר", "מככר", "בפונדיון", "מד'", "סאין", "בסלע", "ר\"ש", "אומר", "שתי", "ידות", "לככר", "משלש", "לקב"]
def paragraph15 : List String := ["חצייה", "לבית", "המנוגע", "וחצי", "חצייה", "לפסול", "את", "הגוייה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev share (whole num den : Nat) : Nat := whole * num / den

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 0).take 4 = ["ר'", "יוחנן", "בן", "ברוקה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["שתי", "ידות", "לככר", "משלש", "לקב"]) ∧
    (share 18 1 3 = 6 ∧ share 6 2 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 7 = ["חצייה", "לבית", "המנוגע", "וחצי", "חצייה", "לפסול", "את"]) ∧
    (share 4 1 2 = 2 ∧ share 2 1 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoMealsOfBread
