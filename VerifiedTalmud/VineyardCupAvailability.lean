import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 150b:11. Rabbi Natan bar Ami answers the field objection by locating the case among winepresses.
MODEL: For this answer model a required cup that may be carried in or supplied locally. Assume the separation rite is then performed and hold other conditions fixed.
-/
namespace Talmud.VineyardCupAvailability
open Catalog

def test (v : Person) (c p n : Prop) := v=«rabbi-natan-bar-ami» ∧ (n ∧ (c ∨ p))

theorem criterion (c n : Prop) :
    (test «rabbi-natan-bar-ami» c True n ∧ ¬test «rabbi-natan-bar-ami» c False n) ↔ n ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (c p n : Prop) (h : test «rabbi-natan-bar-ami» c p n) :
    (test «rabbi-natan-bar-ami» False p n ∧ test «rabbi-natan-bar-ami» c False n) ↔ c ∧ p := by
  simp [test] at * <;> grind

end Talmud.VineyardCupAvailability
