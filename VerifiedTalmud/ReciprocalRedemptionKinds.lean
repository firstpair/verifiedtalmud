import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 108a:22. Rabbi Yehuda HaNasi objects to substitution between ram and lamb after a blemish.
MODEL: Flags denote ram versus lamb. Test only the species-age substitution objection assuming enough redemption money. The alternative permits either direction.
-/
namespace Talmud.ReciprocalRedemptionKinds
open Catalog

def test (v : Person) (a b : Prop) := v=«rabi» ∧ (¬(a ∧ ¬b ∨ ¬a ∧ b))

theorem criterion (a b c : Prop) (h : test «rabi» a b) :
    (test «rabi» b c ↔ test «rabi» a c) ∧ ¬test «rabi» a (¬b) := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (h : ¬test «rabi» a b) (k : ¬test «rabi» b c) :
    test «rabi» a c ∧ ¬test «rabi» c b := by
  simp [test] at * <;> grind

end Talmud.ReciprocalRedemptionKinds
