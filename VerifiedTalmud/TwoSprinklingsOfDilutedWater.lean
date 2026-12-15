import VerifiedTalmud.Catalog
/-! 80a:9–10. Count only purification water in each sprinkling. Under the Rabbis’ rule one act must meet the minimum independently. Take two equal positive contributions of purification water, each half the required amount. Pooling is a hypothetical comparison. -/
namespace Talmud.TwoSprinklingsOfDilutedWater
open Catalog

def paragraph9 : List String := ["תנן", "התם", "צלוחית", "שנפלו", "לתוכה", "מים", "כל", "שהו", "ר\"א", "אומר", "יזה", "שתי", "הזאות", "וחכמים", "פוסלין"]
def paragraph10 : List String := ["בשלמא", "רבנן", "סברי", "יש", "בילה", "והזאה", "צריכה", "שיעור", "ואין", "מצטרפין", "להזאות"]

def words : List String := paragraph9 ++ paragraph10
abbrev sufficient (minimum first second : Nat) := minimum ≤ first ∨ minimum ≤ second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["ר\"א", "אומר"]) else
  false

theorem textualCase (a b m : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 5 = ["יזה", "שתי", "הזאות", "וחכמים", "פוסלין"] ∧
     (words.drop 20).take 6 = ["והזאה", "צריכה", "שיעור", "ואין", "מצטרפין", "להזאות"]) ∧
    (a < m → b < m → ¬ sufficient m a b) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient; omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 8 = ["יש", "בילה", "והזאה", "צריכה", "שיעור", "ואין", "מצטרפין", "להזאות"]) ∧
    (0 < n → n + n ≥ 2*n ∧ ¬ sufficient (2*n) n n) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient; omega

end Talmud.TwoSprinklingsOfDilutedWater
