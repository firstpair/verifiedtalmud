import VerifiedTalmud.Catalog
/-! 59b:7. Record only loss on the cited ground, taking Yehuda’s reply as available. Failure to sign for the first buyer followed by signing for the second is the distinguishing pattern. On the precise signature pattern in the passage, grouping Rav with Meir leaves Yehuda alone on the other side. -/
namespace Talmud.RavFollowsMeirOnTheTwoSignatures
open Catalog

def words : List String := ["דן", "רב", "כר\"מ", "דתניא", "כתב", "לראשון", "ולא", "חתמה", "לו", "לשני", "וחתמה", "לו", "אבדה", "כתובתה", "דברי", "ר\"מ", "רבי", "יהודה", "אומר", "יכולה", "היא", "שתאמר", "נחת", "רוח", "עשיתי", "לבעלי", "אתם", "מה", "לכם", "עלי"]

def loses (p : Person) (first secondSig : Bool) := (p == «rabbi-meir» || p == «rav») && !first && secondSig

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["דן", "רב"]) else
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["כר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["כתב", "לראשון", "ולא", "חתמה", "לו"] ∧
     (words.drop 9).take 3 = ["לשני", "וחתמה", "לו"] ∧
     (words.drop 12).take 2 = ["אבדה", "כתובתה"]) ∧
    (loses «rabbi-meir» x y ≠ loses «rabbi-yehudah-b-ilai» x y ↔ x = false ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (p : Person) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["דן", "רב", "כר\"מ"] ∧
     (words.drop 22).take 4 = ["נחת", "רוח", "עשיתי", "לבעלי"]) ∧
    (p = «rav» ∨ p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai» → (loses p false true = false ↔ p = «rabbi-yehudah-b-ilai»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl|rfl) <;> decide

end Talmud.RavFollowsMeirOnTheTwoSignatures
