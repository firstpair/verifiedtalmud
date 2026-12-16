import VerifiedTalmud.Catalog
/-! 110a:8. The single transition introduces a question completed on 110b. If neither child receives anything the entire estate remains unallocated. The continuation clarifies Rav Pappa’s proposal. On a positive estate of twice n each could receive n. This illustrates the proposal without ruling on it. -/
namespace Talmud.TheQuestionBetweenTwoInheritanceReadings
open Catalog

def words : List String := ["ואלא"]

abbrev remainder532 (estate son daughter : Nat) := estate - (son + daughter)

theorem textualCase (e : Nat) :
    ((words.drop 0).take 1 = ["ואלא"]) ∧
    (remainder532 e 0 0 = e) := by
  refine ⟨by decide, ?_⟩
  unfold remainder532
  omega

theorem consequence (n : Nat) :
    ((words.drop 0).take 1 = ["ואלא"]) ∧
    (0 < n → n < 2*n ∧ remainder532 (2*n) n n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold remainder532
  omega

end Talmud.TheQuestionBetweenTwoInheritanceReadings
