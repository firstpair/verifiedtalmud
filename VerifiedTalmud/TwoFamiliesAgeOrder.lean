import VerifiedTalmud.Catalog
/-! 123a:15. In Rav’s account people matched Rebecca’s sons with Laban’s daughters by seniority. For either daughter exactly one of the two sons fits that prediction. If one pair satisfies the proposed seniority rule, the remaining pair does too. The claim concerns what people said at the crossroads. -/
namespace Talmud.TwoFamiliesAgeOrder
open Catalog

def words : List String := ["רב", "אמר", "לעולם", "רכות", "ממש", "ולא", "גנאי", "הוא", "לה", "אלא", "שבח", "הוא", "לה", "שהיתה", "שומעת", "על", "פרשת", "דרכים", "בני", "אדם", "שהיו", "אומרים", "שני", "בנים", "יש", "לה", "לרבקה", "שתי", "בנות", "יש", "לו", "ללבן", "גדולה", "לגדול", "וקטנה", "לקטן"]

def sameRank (olderSon olderDaughter : Bool) := olderSon == olderDaughter

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "אמר"]) else
  if p = «rebecca» then decide ((words.drop 26).take 1 = ["לרבקה"]) else
  if p = «laban» then decide ((words.drop 31).take 1 = ["ללבן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rebecca» = true ∧
     inPassage «laban» = true ∧
     (words.drop 22).take 10 = ["שני", "בנים", "יש", "לה", "לרבקה", "שתי", "בנות", "יש", "לו", "ללבן"] ∧
     (words.drop 32).take 4 = ["גדולה", "לגדול", "וקטנה", "לקטן"]) ∧
    (sameRank true d ≠ sameRank false d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rebecca» = true ∧
     inPassage «laban» = true ∧
     (words.drop 32).take 4 = ["גדולה", "לגדול", "וקטנה", "לקטן"]) ∧
    (sameRank (!s) (!d) = sameRank s d) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.TwoFamiliesAgeOrder
