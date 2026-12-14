import VerifiedTalmud.Catalog
/-! 11a:11–12. The first flag marks Rav’s instruction to pay with a good ax, which suggests no appraisal; the second his silence when his students questioned it, which the Gemara reads as appraisal after all. Rav Kahana is not linked. Rav Kahana and Rav Asi, one each. -/
namespace Talmud.BrokenAxReplacedWithAGoodOne
open Catalog

def paragraph11 : List String := ["ת\"ש", "דההוא", "גברא", "דשאיל", "נרגא", "מחבריה", "תברה", "אתא", "לקמיה", "דרב", "א\"ל", "זיל", "שלים", "ליה", "נרגא", "מעליא", "ש\"מ", "אין", "שמין"]
def paragraph12 : List String := ["אדרבה", "מדאמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "דינא", "הכי", "ושתיק", "ש\"מ", "שמין"]

def words : List String := paragraph11 ++ paragraph12
abbrev appraised (ravSaidPayGoodAx ravSilent : Bool) := !ravSaidPayGoodAx || ravSilent
abbrev questioners (kahana assi : Nat) : Nat := kahana + assi

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 3 = ["אתא", "לקמיה", "דרב"]) else
  if p = «rav-assi» then decide ((words.drop 24).take 3 = ["ורב", "אסי", "לרב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 19).take 13 = ["אדרבה", "מדאמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "דינא", "הכי", "ושתיק", "ש\"מ", "שמין"]) ∧
    (appraised true true = true ∧ appraised true false = false ∧ appraised false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 20).take 7 = ["מדאמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב"]) ∧
    (a = 1 → b = 1 → questioners a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold questioners
  omega

end Talmud.BrokenAxReplacedWithAGoodOne
