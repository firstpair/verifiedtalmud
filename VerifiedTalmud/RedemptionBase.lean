import VerifiedTalmud.Catalog
/-! 30a:10–13. CASES Restrict the comparison to the two transitions between one and two hundred dinars. -/
namespace Talmud.RedemptionBase
open Catalog

inductive Event where | resale | change deriving DecidableEq
def base (speaker : Person) (e : Event) (first last amount : Nat) :=
  ((speaker = «rabi» ∧ e = .resale) ∨ (speaker = «rabbi-dostai-b-yehuda» ∧ e = .change)) ∧
  ((first = 100 ∧ last = 200 ∧ amount = first) ∨ (first = 200 ∧ last = 100 ∧ amount = last))

theorem invariant (a b c : Nat) :
    base «rabi» .resale a b c ↔ base «rabbi-dostai-b-yehuda» .change a b c := by simp [base]

theorem lower (a b c : Nat) (h : base «rabbi-dostai-b-yehuda» .change a b c) :
    c = min a b ∧ c + 100 = max a b := by
  unfold base at h; omega

end Talmud.RedemptionBase
