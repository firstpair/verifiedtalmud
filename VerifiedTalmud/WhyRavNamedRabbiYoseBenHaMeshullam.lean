import VerifiedTalmud.Catalog
/-! 24a:1–2. First flag: Rav said the halakha follows the whole chapter; second: he also named Rabbi Yose ben HaMeshullam. The second ruling is needed so the first is not read as referring only to him. Two; “the whole chapter” would then cover his two rulings. -/
namespace Talmud.WhyRavNamedRabbiYoseBenHaMeshullam
open Catalog

def paragraph1 : List String := ["הלכה", "כרבי", "יוסי", "בן", "המשולם", "למה", "לי"]
def paragraph2 : List String := ["אי", "אמר", "הלכתא", "דכוליה", "פירקין", "ולא", "אמר", "הלכתא", "כר'", "יוסי", "בן", "המשולם", "הוה", "אמינא", "אדרבי", "יוסי", "בן", "המשולם", "קאי", "ומאי", "בכוליה", "פירקין", "דר'", "יוסי", "תרתי", "אמר", "ופלוגתא", "דברייתא", "פלוגתא", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev namedExplicitly (wholeChapter extraNaming : Bool) : Bool := wholeChapter && extraNaming
abbrev rulings : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 1).take 4 = ["כרבי", "יוסי", "בן", "המשולם"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 0).take 7 = ["הלכה", "כרבי", "יוסי", "בן", "המשולם", "למה", "לי"]) ∧
    (namedExplicitly true true = true ∧ namedExplicitly w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (k : Nat) :
    (inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 31).take 2 = ["תרתי", "אמר"]) ∧
    (rulings = 2 ∧ (k < rulings → k ≤ 1)) := by
  refine ⟨by decide, ?_⟩
  unfold rulings
  omega

end Talmud.WhyRavNamedRabbiYoseBenHaMeshullam
