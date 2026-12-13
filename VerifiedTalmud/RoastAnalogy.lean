import VerifiedTalmud.Catalog

namespace Talmud.RoastAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:5:4.
MODELING: A named benchmark, with no fixed numeric value. Compare it with completion for foods ordinarily turned. No conclusion about all soaking or the schools’ final rulings. -/

def benchmark (eponym : Person) (partialLevel done : Nat) :=
  eponym = «ben-derosai» ∧ partialLevel ≤ done
def test (reader : Person) (turns : Prop) (done full : Nat) :=
  reader = «rav-zera» ∧ (turns → full ≤ done)

theorem gap (t : Prop) (b d f : Nat) :
    benchmark «ben-derosai» b d ∧ ¬ test «rav-zera» t d f ↔
    t ∧ b ≤ d ∧ d < f := by
  by_cases h : t <;> simp [benchmark,test,h] <;> omega

theorem witness (b f : Nat) :
    (∃ d, benchmark «ben-derosai» b d ∧ ¬ test «rav-zera» True d f) ↔ b < f := by
  simp only [gap,true_and]
  constructor
  · rintro ⟨d,h⟩
    omega
  · exact fun h => ⟨b,Nat.le_refl b,h⟩

theorem noTurning (d f : Nat) (h : d < f) :
    test «rav-zera» False d f ∧ ¬ test «rav-zera» True d f := by
  simp [test,h]

end Talmud.RoastAnalogy
