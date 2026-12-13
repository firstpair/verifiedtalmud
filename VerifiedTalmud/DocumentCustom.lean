import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 9:9:3. Rav as reported by Zeira and Abuna on the burden where the husband asserts writing and the wife denies it.
MODEL: Test the party who bears proof, with Bool true representing the husband.
-/
namespace Talmud.DocumentCustom
open Catalog

def burden (v : Person) (writtenLocally husband : Bool) :=
  v = «rav» ∧ husband ≠ writtenLocally

theorem exclusive (w : Bool) :
    burden «rav» w true ↔ ¬ burden «rav» w false := by
  cases w <;> simp [burden]

theorem identifies (party a b : Bool) :
    (burden «rav» a party ↔ burden «rav» b party) ↔ a = b := by
  cases party <;> cases a <;> cases b <;> simp [burden]

theorem jointFlip (w p : Bool) :
    burden «rav» (!w) (!p) ↔ burden «rav» w p := by
  cases w <;> cases p <;> simp [burden]

end Talmud.DocumentCustom
