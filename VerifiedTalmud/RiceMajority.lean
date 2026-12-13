import VerifiedTalmud.Catalog
/-! 51a:2. Rav Ashi’s two responses concern public conduct and local diet. Compare strict majorities only. The passage supplies neither a tie-breaker nor a rule for populations outside the two modeled groups. -/
namespace Talmud.RiceMajority
open Catalog

def refrain (p : Person) (rice grain : Nat) := p = «rav-ashi» ∧ grain < rice
def permit (p : Person) (rice grain : Nat) := p = «rav-ashi» ∧ rice < grain
theorem omitted (r g : Nat) : ¬permit «rav-ashi» r g ∧ ¬refrain «rav-ashi» r g ↔ r = g := by
  simp [permit,refrain]; omega
theorem switch (r g incoming : Nat) (h : refrain «rav-ashi» r g) :
    permit «rav-ashi» r (g+incoming) ↔ r-g < incoming := by
  have := h.2; simp [permit]; omega
theorem pooling (a b c d : Nat) (x : refrain «rav-ashi» a b) (y : permit «rav-ashi» c d) :
    refrain «rav-ashi» (a+c) (b+d) ↔ d-c < a-b := by
  have := x.2; have := y.2; simp [refrain]; omega
theorem tie (r g : Nat) (h : refrain «rav-ashi» r g) :
    ¬permit «rav-ashi» r (g+(r-g)) ∧ permit «rav-ashi» r (g+(r-g+1)) := by
  rw [switch _ _ _ h,switch _ _ _ h]; omega

end Talmud.RiceMajority
