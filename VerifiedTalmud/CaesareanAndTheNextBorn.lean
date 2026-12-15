import VerifiedTalmud.Catalog
/-! 47b:15–16. The first flag marks Rabbi Shimon’s view, the second the child born after a caesarean. The first takes the firstborn’s inheritance, the second is redeemed for five sela. ר"ש of the mishna is Rabbi Shimon bar Yoḥai. The flags are as before. For him one who is firstborn in one respect is a firstborn; the first Tanna holds he is not, so no redemption is due. -/
namespace Talmud.CaesareanAndTheNextBorn
open Catalog

def paragraph15 : List String := ["רש\"א", "הראשון", "לנחלה", "והשני", "לחמש", "סלעים", "ר\"ש", "לטעמיה", "דאמר", "(ויקרא", "יב,", "ה)", "תלד", "לרבות", "יוצא", "דופן"]
def paragraph16 : List String := ["והשני", "לחמש", "סלעים", "קסבר", "בכור", "לדבר", "אחד", "הוי", "בכור:"]

def words : List String := paragraph15 ++ paragraph16
abbrev redemption (followsShimon afterCaesarean : Bool) : Nat := if followsShimon && afterCaesarean then 5 else 0

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 2 = ["ר\"ש", "לטעמיה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["רש\"א", "הראשון", "לנחלה", "והשני", "לחמש", "סלעים"]) ∧
    (redemption true true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 5 = ["קסבר", "בכור", "לדבר", "אחד", "הוי"]) ∧
    (redemption false a = 0) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CaesareanAndTheNextBorn
