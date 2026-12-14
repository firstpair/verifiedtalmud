import VerifiedTalmud.Catalog
/-! 38b:9–11. Aspects 0 to 7 are the eight he lists as like the first placement: outside, night, non-priests, a service vessel, the corner, the finger, laundering and the remainder. Aspects 8 to 11 are the four he lists as like the last. They may be done after the owner’s death, they do not permit the offering, they do not render it piggul, and they do not bring it inside: four respects, against eight like the first. -/
namespace Talmud.LikeTheFirstOrLikeTheLast
open Catalog

def paragraph9 : List String := ["אמר", "רב", "פפא", "יש", "מהן", "כתחלתו", "ויש", "מהן", "כסופו"]
def paragraph10 : List String := ["חוץ", "ולילה", "זרות", "וכלי", "שרת", "קרן", "ואצבע", "כיבוס", "ושירים", "כתחלתן"]
def paragraph11 : List String := ["מיתה", "לא", "שריא", "ולא", "מפגלא", "ולא", "עיילא", "לגואי", "כסופן"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev likeFirstPlacement (aspect : Nat) : Bool := aspect < 8

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "רב", "פפא", "יש"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 5 = ["חוץ", "ולילה", "זרות", "וכלי", "שרת"]) ∧
    (likeFirstPlacement 0 = true ∧ likeFirstPlacement 7 = true ∧ likeFirstPlacement 8 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 19).take 5 = ["מיתה", "לא", "שריא", "ולא", "מפגלא"]) ∧
    (likeFirstPlacement 11 = false ∧ (List.range 12).countP (fun a => likeFirstPlacement a) = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeTheFirstOrLikeTheLast
