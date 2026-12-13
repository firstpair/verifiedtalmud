import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 39b:5. Compare the amended wording of Rav at 39b:3–4 with Shmuel at 39b:5.
MODEL: Only animal meat, unidentified fish pieces and cheese. Two separate headings versus a joint heading.
-/
namespace Talmud.FishHeading
open Catalog

inductive Product where
  | meat | fish | cheese
open Product
def heading (v : Person) : Product → Nat
  | meat => 1
  | fish => if v = «rav» then 2 else 1
  | cheese => 0

theorem equivalent (p : Product) :
    (0 < heading «rav» p ↔ 0 < heading «shmuel-(amora)» p) := by
  cases p <;> decide

theorem distinguishes (p : Product) :
    (heading «rav» p ≠ heading «shmuel-(amora)» p) ↔ p = fish := by
  cases p <;> simp [heading, «rav», «shmuel-(amora)»]

end Talmud.FishHeading
