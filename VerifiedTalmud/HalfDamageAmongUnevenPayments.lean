import VerifiedTalmud.Catalog
/-! 3b:1. Measure payments in the same unit as the damage. Payment not equal to the damage itself is not paid by its value. Assume positive damage. The list that precedes this paragraph, from 3a:11, contains double payment and payments of four and five times the principal. Full damage joins the list only because half damage is taught. -/
namespace Talmud.HalfDamageAmongUnevenPayments
open Catalog

def words : List String := ["שאינו", "משתלם", "בראש", "הוא", "תנא", "נמי", "חצי", "נזק", "דממון", "שאינו", "משתלם", "בראש", "הוא", "ואיידי", "דקא", "בעי", "למיתנא", "חצי", "נזק", "תנא", "נמי", "נזק:"]

abbrev uneven2158 (paid damage : Nat) := paid ≠ damage

theorem textualCase (p d : Nat) :
    ((words.drop 0).take 4 = ["שאינו", "משתלם", "בראש", "הוא"] ∧
     (words.drop 4).take 4 = ["תנא", "נמי", "חצי", "נזק"]) ∧
    (0 < d → 2 * p = d → uneven2158 p d) := by
  refine ⟨by decide, ?_⟩
  unfold uneven2158
  omega

theorem consequence (d : Nat) :
    ((words.drop 13).take 9 = ["ואיידי", "דקא", "בעי", "למיתנא", "חצי", "נזק", "תנא", "נמי", "נזק:"]) ∧
    (0 < d → uneven2158 (2 * d) d ∧ uneven2158 (4 * d) d ∧ uneven2158 (5 * d) d ∧ ¬ uneven2158 d d) := by
  refine ⟨by decide, ?_⟩
  unfold uneven2158
  omega

end Talmud.HalfDamageAmongUnevenPayments
