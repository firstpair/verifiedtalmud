import VerifiedTalmud.Catalog
/-! 65b:6. Measure the principal as four units of size q. The additional fifth of the enlarged amount is one such unit, each time on the original principal. The four additions match a single principal, so principal and additions together equal twice the original. -/
namespace Talmud.RepeatedFifthsOnOnePrincipal
open Catalog

def words : List String := ["התורה", "ריבתה", "חמישיות", "הרבה", "בקרן", "אחת"]

abbrev owed241 (quarter oaths : Nat) := 4 * quarter + oaths * quarter

theorem textualCase (q n : Nat) :
    ((words.drop 0).take 6 = ["התורה", "ריבתה", "חמישיות", "הרבה", "בקרן", "אחת"]) ∧
    (owed241 q (n+1) = owed241 q n + q) := by
  refine ⟨by decide, ?_⟩
  simp [owed241, Nat.add_mul, Nat.add_assoc]

theorem consequence (q : Nat) :
    ((words.drop 2).take 4 = ["חמישיות", "הרבה", "בקרן", "אחת"]) ∧
    (owed241 q 4 = 2 * (4 * q)) := by
  refine ⟨by decide, ?_⟩
  unfold owed241
  omega

end Talmud.RepeatedFifthsOnOnePrincipal
