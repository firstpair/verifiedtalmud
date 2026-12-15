import VerifiedTalmud.Catalog
/-! 91a:15–16. One might think one set suffices; the word “or” teaches a set for each, here 1 + 1. The first flag marks Rabbi Yoshiya’s view, the next two the details stated. For Rabbi Yoshiya two details together are needed unless the verse separates them; for Rabbi Yonatan either suffices, so the word “or” seems superfluous. -/
namespace Talmud.VowAndGiftTogetherStillNeedLibations
open Catalog

def paragraph15 : List String := ["הניחא", "לרבי", "יאשיה", "אלא", "לר'", "יונתן", "למה", "לי", "סלקא", "דעתך", "אמינא", "אייתי", "נדר", "לחודיה", "ליבעי", "נסכים", "אייתי", "נדבה", "לחודיה", "ליבעי", "נסכים", "אייתי", "נדר", "ונדבה", "תיסגי", "בנסכים", "דחד", "קמ\"ל"]
def paragraph16 : List String := ["או", "במועדיכם", "למה", "לי", "סלקא", "דעתך", "אמינא", "הני", "מילי", "דקא", "מייתי", "עולה", "בנדר", "ושלמים", "בנדבה", "אי", "נמי", "איפכא"]

def words : List String := paragraph15 ++ paragraph16
abbrev libationSets (vow gift : Nat) : Nat := vow + gift
abbrev bothNeeded (yoshiya : Bool) (one two : Bool) : Bool := if yoshiya then one && two else one || two

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 1).take 2 = ["לרבי", "יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 4).take 2 = ["לר'", "יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 21).take 6 = ["אייתי", "נדר", "ונדבה", "תיסגי", "בנסכים", "דחד"]) ∧
    (libationSets 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 0).take 8 = ["הניחא", "לרבי", "יאשיה", "אלא", "לר'", "יונתן", "למה", "לי"]) ∧
    (bothNeeded true a b = (a && b) ∧ bothNeeded false a b = (a || b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VowAndGiftTogetherStillNeedLibations
