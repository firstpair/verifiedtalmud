import VerifiedTalmud.Catalog
/-! 107a:11–13. She heard of his death from one witness; since one witness lets her remarry, it also lets her receive sustenance. Rav Sheshet’s earlier explanation (a third party) is rejected. They cannot take his estate on one witness; two are needed. -/
namespace Talmud.OneWitnessForWifeNotChildren
open Catalog

def paragraph11 : List String := ["אמר", "רב", "ששת", "במשרה", "את", "אשתו", "ע\"י", "שליש", "אי", "הכי", "בניו", "ובנותיו", "נמי", "כשהשרה", "לזו", "ולא", "השרה", "לזו", "מאי", "פסקא"]
def paragraph12 : List String := ["אלא", "אמר", "רב", "פפא", "כששמעה", "בו", "שמת", "בעד", "אחד", "היא", "דאי", "בעית", "אינסובי", "בעד", "אחד", "מצי", "מינסבא", "מזוני", "נמי", "יהבינן", "לה"]
def paragraph13 : List String := ["בניו", "ובנותיו", "דאי", "בעו", "למיחת", "לנכסיו", "בעד", "אחד", "לא", "מצו", "נחתי", "מזוני", "נמי", "לא", "יהבינן", "להו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev mayCollect (wife : Bool) (witnesses : Nat) : Bool := (wife && 1 ≤ witnesses) || 2 ≤ witnesses

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rav-pappa» then decide ((words.drop 22).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 5 = ["כששמעה", "בו", "שמת", "בעד", "אחד"]) ∧
    (mayCollect true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 47).take 5 = ["בעד", "אחד", "לא", "מצו", "נחתי"]) ∧
    (mayCollect false 1 = false ∧ mayCollect false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWitnessForWifeNotChildren
