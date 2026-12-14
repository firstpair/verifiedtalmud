import VerifiedTalmud.Catalog
/-! 23a:6–7. The flags say he ate the first and the second piece. One piece is certainly fat, so a sin offering is owed with a provisional guilt offering; both pieces bring three. The first flag says the ruling follows Rabbi Yosei, the second that the offering comes for a sin. Rabbi Yosei forbids two to share an offering for a sin. -/
namespace Talmud.FatAndLeftoverFatInDoubt
open Catalog

def paragraph6 : List String := ["חתיכת", "חלב", "וחתיכת", "חלב", "נותר", "אכל", "אחת", "מהן", "ואין", "יודע", "איזה", "מהן", "אכל", "מביא", "חטאת", "ואשם", "תלוי", "אכל", "את", "השניה", "מביא", "ג'", "חטאות"]
def paragraph7 : List String := ["אכל", "אחד", "את", "הראשונה", "ובא", "אחר", "ואכל", "את", "השניה", "זה", "מביא", "חטאת", "ואשם", "תלוי", "וזה", "מביא", "חטאת", "ואשם", "תלוי", "ר\"ש", "אומר", "זה", "מביא", "חטאת", "וזה", "מביא", "חטאת", "ושניהן", "מביאין", "חטאת", "אחת", "ר'", "יוסי", "אומר", "כל", "חטאת", "שהיא", "באה", "על", "חטא", "אין", "שנים", "מביאין", "אותה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev sinOfferings (ateFirst ateSecond : Bool) : Nat := if ateFirst && ateSecond then 3 else if ateFirst || ateSecond then 1 else 0
abbrev twoMayShare (yoseiView forSin : Bool) : Bool := !(yoseiView && forSin)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 55).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 12 = ["אכל", "אחת", "מהן", "ואין", "יודע", "איזה", "מהן", "אכל", "מביא", "חטאת", "ואשם", "תלוי"]) ∧
    (sinOfferings true false = 1 ∧ sinOfferings true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 55).take 12 = ["יוסי", "אומר", "כל", "חטאת", "שהיא", "באה", "על", "חטא", "אין", "שנים", "מביאין", "אותה:"]) ∧
    (twoMayShare a b = false ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FatAndLeftoverFatInDoubt
