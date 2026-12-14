import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 28a:4-6. Rabbi Shimon permits direct use of the male offspring while the school distinguishes the Sages’ position.
MODEL: Hold present fitness fixed and test the inference to rejection of permanent disqualification. Assume prior rejection reaches the offspring only if it is both inherited and lasting.
-/
namespace Talmud.LivingOffspringException
open Catalog

def test (v : Person) (h l d : Prop) := v=«shimon-bar-yochai» ∧ ((d → ¬(h ∧ l)))

theorem criterion (h l : Prop) :
    test «shimon-bar-yochai» h l False ∧ ¬test «shimon-bar-yochai» h l True ↔ h ∧ l := by
  simp [test] at * <;> grind

theorem boundary (h l : Prop) (q : test «shimon-bar-yochai» h l True) :
    ¬test «shimon-bar-yochai» True l True ↔ ¬h ∧ l := by
  simp [test] at * <;> grind

end Talmud.LivingOffspringException
