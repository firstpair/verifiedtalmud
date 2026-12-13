import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 99b:19-20. Rabbi Samuel bar Nahmani transmits Rabbi Yonatan’s reading of the verse to Joshua as a blessing.
MODEL: Compare with the neighboring prohibition of self-exemption without attributing that teaching to the same pair. Test whether the verse alone or an independent ground is needed to bar self-exemption. The model’s two grounds are exhaustive by stipulation.
-/
namespace Talmud.BlessingWithoutExemption
open Catalog

def test (v w : Person) (b c i e : Prop) := v=«rabbi-shmuel-b-nahmani» ∧ w=«rabbi-yonatan» ∧ (b ∧ ¬c ∧ (e ↔ ¬c ∧ ¬i))

theorem criterion (b c i e : Prop) (h : test «rabbi-shmuel-b-nahmani» «rabbi-yonatan» b c i e) (q : ¬e) :
    i ∧ ¬(¬c → e) := by
  simp [test,«rabbi-shmuel-b-nahmani»,«rabbi-yonatan»] at * <;> grind

theorem boundary (b c : Prop) :
    test «rabbi-shmuel-b-nahmani» «rabbi-yonatan» b c False True ∧ test «rabbi-shmuel-b-nahmani» «rabbi-yonatan» b c True False ↔ b ∧ ¬c := by
  simp [test,«rabbi-shmuel-b-nahmani»,«rabbi-yonatan»] at * <;> grind

end Talmud.BlessingWithoutExemption
