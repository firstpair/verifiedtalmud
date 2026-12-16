import VerifiedTalmud.Catalog
/-! 70b:4. The forms share a unit. The threshold is a parameter because the Gemara asks which law applies. For any positive equal portions their total reaches three portions, independently of the legal application. -/
namespace Talmud.CombiningThreeFormsOfGrain
open Catalog

def words : List String := ["ומצטרפין", "זה", "עם", "זה:", "תנא", "התבואה", "והקמחים", "והבציקות", "מצטרפין", "זה", "עם", "זה", "למאי", "הלכתא"]

abbrev joins192 (grain flour dough target : Nat) := target ≤ grain + flour + dough

theorem textualCase (g f d t : Nat) :
    ((words.drop 5).take 7 = ["התבואה", "והקמחים", "והבציקות", "מצטרפין", "זה", "עם", "זה"]) ∧
    (joins192 g f d t ↔ t - (g + f) ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold joins192
  omega

theorem consequence (n : Nat) :
    ((words.drop 8).take 6 = ["מצטרפין", "זה", "עם", "זה", "למאי", "הלכתא"]) ∧
    (0 < n → n < 3*n ∧ joins192 n n n (3*n)) := by
  refine ⟨by decide, ?_⟩
  unfold joins192
  omega

end Talmud.CombiningThreeFormsOfGrain
