import VerifiedTalmud.Catalog
/-! 7b:16. He reads the declaration as already made by the time of prayer. The numbers are positions in the sequence. He puts prayer before personal petition, reversing the precedence. -/
namespace Talmud.TwoOrdersOfPetitionAndPrayer
open Catalog

def words : List String := ["ור\"א", "נמי", "הכתיב", "אשפוך", "לפניו", "שיחי", "הכי", "קאמר", "אשפוך", "לפניו", "שיחי", "בזמן", "שצרתי", "לפניו", "אגיד", "ור'", "יהושע", "נמי", "הכתיב", "תפלה", "לעני", "כי", "יעטוף", "הכי", "קאמר", "אימתי", "תפלה", "לעני", "בזמן", "שלפני", "ה'", "ישפוך", "שיחו"]

abbrev eliezer198 (need prayer : Nat) := need < prayer
abbrev yehoshua198 (need prayer : Nat) := prayer < need

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["ור\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 15).take 2 = ["ור'", "יהושע"]) else
  false

theorem textualCase (n p : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 7 = ["אשפוך", "לפניו", "שיחי", "בזמן", "שצרתי", "לפניו", "אגיד"]) ∧
    (eliezer198 n p → n + 1 ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold eliezer198
  omega

theorem consequence (n p : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 8 = ["אימתי", "תפלה", "לעני", "בזמן", "שלפני", "ה'", "ישפוך", "שיחו"]) ∧
    (yehoshua198 n p → ¬ eliezer198 n p) := by
  refine ⟨by decide, ?_⟩
  unfold yehoshua198 eliezer198
  omega

end Talmud.TwoOrdersOfPetitionAndPrayer
