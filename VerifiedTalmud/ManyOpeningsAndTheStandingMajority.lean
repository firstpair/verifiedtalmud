import VerifiedTalmud.Catalog
/-! 11a:10. Give n openings one unit each and provide one more unit of standing wall than the total open width. Use the strict inequality in the corrected wording of this baraita. Equality fails this formulation. -/
namespace Talmud.ManyOpeningsAndTheStandingMajority
open Catalog

def words : List String := ["שרובן", "ס\"ד", "אלא", "אימא", "שריבה", "בהן", "פתחים", "וחלונות", "ובלבד", "שיהא", "עומד", "מרובה", "על", "הפרוץ"]

abbrev passes (solid gaps : Nat) := gaps < solid

theorem textualCase (n : Nat) :
    ((words.drop 0).take 8 = ["שרובן", "ס\"ד", "אלא", "אימא", "שריבה", "בהן", "פתחים", "וחלונות"]) ∧
    (passes (n+1) n) := by
  refine ⟨by decide, ?_⟩
  unfold passes
  omega

theorem consequence (s g : Nat) :
    ((words.drop 8).take 6 = ["ובלבד", "שיהא", "עומד", "מרובה", "על", "הפרוץ"]) ∧
    (passes s g ↔ s + g < 2*s) := by
  refine ⟨by decide, ?_⟩
  unfold passes
  omega

end Talmud.ManyOpeningsAndTheStandingMajority
