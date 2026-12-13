import VerifiedTalmud.Catalog
/-! 58b:10. With Abaye’s four-cubit rope, a measured length of four times a whole number plus one through three more cubits requires exactly one further placement. Two counts that each reach the target for the first time on their last placement must agree. This concerns rope lengths along the measurement, without inferring the slope. -/
namespace Talmud.AbayesFourCubitMeasuringRope
open Catalog

def words : List String := ["אם", "אינו", "יכול", "להבליעו:", "תנו", "רבנן", "כיצד", "מקדרין", "תחתון", "כנגד", "לבו", "עליון", "כנגד", "מרגלותיו", "אמר", "אביי", "נקיטינן", "אין", "מקדרין", "אלא", "בחבל", "של", "ארבע", "אמות"]

def reach (placements : Nat) := 4 * placements

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 15).take 1 = ["אביי"]) else
  false

theorem textualCase (n r : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 10 = ["אמר", "אביי", "נקיטינן", "אין", "מקדרין", "אלא", "בחבל", "של", "ארבע", "אמות"]) ∧
    (1 ≤ r → r ≤ 3 → reach n < 4*n+r ∧ 4*n+r ≤ reach (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold reach
  omega

theorem consequence (a b d : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 7 = ["אין", "מקדרין", "אלא", "בחבל", "של", "ארבע", "אמות"]) ∧
    (reach a < d → d ≤ reach (a+1) → reach b < d → d ≤ reach (b+1) → a = b) := by
  refine ⟨by decide, ?_⟩
  unfold reach
  omega

end Talmud.AbayesFourCubitMeasuringRope
