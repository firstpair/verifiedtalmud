import VerifiedTalmud.Catalog
/-! 24b:11–12. The flags mark that the verse says “hand” and that it says “finger”. Either word alone limits the rite to the right hand. The flags mark that the verse mentions a finger and that it mentions the priesthood. On the Gemara’s answer for Rabbi Shimon, finger needs no priesthood, but priesthood needs finger. -/
namespace Talmud.RightFingerWithoutPriesthood
open Catalog

def paragraph11 : List String := ["מי", "בעי", "ר\"ש", "תרתי", "והתניא", "רבי", "שמעון", "אומר", "כל", "מקום", "שנאמר", "יד", "אינו", "אלא", "ימין", "אצבע", "אינו", "אלא", "ימין"]
def paragraph12 : List String := ["אצבע", "לא", "בעיא", "כהונה", "כהונה", "בעיא", "אצבע"]

def words : List String := paragraph11 ++ paragraph12
abbrev rightOnly (handWord fingerWord : Bool) : Bool := handWord || fingerWord
abbrev limitsToRight (finger priesthood : Bool) : Bool := finger

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 5 = ["רבי", "שמעון", "אומר", "כל", "מקום"]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 7 = ["כל", "מקום", "שנאמר", "יד", "אינו", "אלא", "ימין"]) ∧
    (rightOnly true f = true ∧ rightOnly h true = true ∧ rightOnly false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (f p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 7 = ["אצבע", "לא", "בעיא", "כהונה", "כהונה", "בעיא", "אצבע"]) ∧
    (limitsToRight true false = true ∧ limitsToRight false true = false ∧ (limitsToRight f p = true → f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.RightFingerWithoutPriesthood
