import VerifiedTalmud.Catalog
/-! 98b:12–13. The first flag marks a paternal brother, the second a priest. Maternal brothers perform ḥalitza and paternal brothers levirate marriage. Levirate marriage could make a priest marry a woman forbidden to him, so priests perform ḥalitza and the others levirate marriage. -/
namespace Talmud.PaternalAndMaternalBrothersPriests
open Catalog

def paragraph12 : List String := ["מקצתן", "אחין", "ומקצתן", "שאין", "אחין", "האחין", "חולצין", "ושאין", "אחין", "מייבמין", "מאי", "קאמר", "אמר", "רב", "ספרא", "הכי", "קאמר", "מקצתן", "אחין", "מן", "האב", "ומקצתן", "אחין", "מן", "האם", "אחין", "מן", "האם", "חולצין", "ואחין", "מן", "האב", "מייבמין"]
def paragraph13 : List String := ["מקצתן", "כהנים", "ומקצתן", "שאינן", "כהנים", "כהנים", "חולצין", "שאינן", "כהנים", "מייבמין", "מקצתן", "כהנים", "ומקצתן", "אחין", "מן", "האם", "אלו", "ואלו", "חולצין", "ולא", "מייבמין"]

def words : List String := paragraph12 ++ paragraph13
abbrev yibbum (paternal priest : Bool) : Bool := paternal && !priest

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 13).take 2 = ["רב", "ספרא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 25).take 8 = ["אחין", "מן", "האם", "חולצין", "ואחין", "מן", "האב", "מייבמין"]) ∧
    (yibbum true false = true ∧ yibbum false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 38).take 5 = ["כהנים", "חולצין", "שאינן", "כהנים", "מייבמין"]) ∧
    (yibbum b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PaternalAndMaternalBrothersPriests
