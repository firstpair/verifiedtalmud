import VerifiedTalmud.Catalog
/-! 7b:9–10. Rav Yehuda reports four rulings following Rabbi Eliezer; one was stated before. Count hours of relief. A full day of twenty-four hours is required. -/
namespace Talmud.HalakhaFollowsRabbiEliezerInFour
open Catalog

def paragraph9 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "אליעזר", "בארבע", "חדא", "דאמרן"]
def paragraph10 : List String := ["ואידך", "המקשה", "כמה", "תשפה", "ותהא", "זבה", "מעת", "לעת", "דברי", "ר\"א", "והלכה", "כדבריו"]

def words : List String := paragraph9 ++ paragraph10
abbrev zavaInLabour (reliefHours : Nat) (sawBlood : Bool) : Bool := decide (24 ≤ reliefHours) && sawBlood

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 3 = ["אמר", "שמואל", "הלכה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 4 = ["הלכה", "כרבי", "אליעזר", "בארבע"]) else
  false

theorem textualCase (f s : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 6 = ["הלכה", "כרבי", "אליעזר", "בארבע", "חדא", "דאמרן"]) ∧
    (f = 4 → s = 1 → f - s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 7 = ["המקשה", "כמה", "תשפה", "ותהא", "זבה", "מעת", "לעת"]) ∧
    (zavaInLabour 24 true = true ∧ zavaInLabour 23 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaFollowsRabbiEliezerInFour
