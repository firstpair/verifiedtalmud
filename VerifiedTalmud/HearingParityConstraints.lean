import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 3:9:6. Rabbi Yose son of Rabbi Abun reports Rav Yosef’s parallel requirements for posture and opportunity to speak.
MODEL: Two parties with separate binary standing and uncurtailed-speech flags. Model parity, without treating equal curtailment as independently permissible.
-/
namespace Talmud.HearingParityConstraints
open Catalog

def test (v w : Person) (a b c d : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ w=«rav-yosef-b-chiyya» ∧ ((a ↔ b) ∧ (c ↔ d))

theorem criterion (a b c d : Prop) (h : test «rebbi-yose-b-rebbu-abun» «rav-yosef-b-chiyya» a b c d) :
    test «rebbi-yose-b-rebbu-abun» «rav-yosef-b-chiyya» b a d c ∧ ¬test «rebbi-yose-b-rebbu-abun» «rav-yosef-b-chiyya» b a (¬d) c := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rebbi-yose-b-rebbu-abun» «rav-yosef-b-chiyya» a b c d) (p : c ∨ d) :
    test «rebbi-yose-b-rebbu-abun» «rav-yosef-b-chiyya» a b True True ∧ c ∧ d := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.HearingParityConstraints
