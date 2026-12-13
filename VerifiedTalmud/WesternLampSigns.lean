import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 6:3:5. Three signs are reported as constant during Simeon the Just’s lifetime and variable thereafter.
MODEL: Track right-hand lot, western lamp and whitening thread. Preserve the Hebrew western against English Easternmost. Posthumous variation is not a claim about joint frequencies.
-/
namespace Talmud.WesternLampSigns
open Catalog

def test (v : Person) (l r b t : Prop) := v=«shimon-hatzaddik» ∧ ((l → r ∧ b ∧ t))

theorem criterion (r b t : Prop) :
    ¬test «shimon-hatzaddik» True r b t ↔ ¬r ∨ ¬b ∨ ¬t := by
  simp [test] at * <;> grind

theorem boundary (r b t : Prop) (h : test «shimon-hatzaddik» True r b t) :
    r ∧ test «shimon-hatzaddik» False r b t ∧ test «shimon-hatzaddik» False (¬r) b t := by
  simp [test] at * <;> grind

end Talmud.WesternLampSigns
