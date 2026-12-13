import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 13:4:3. Compare Yohanan and Resh Lakish on acknowledging one of two claimed kinds, and Rav on a single oath.
MODEL: Two distinct kinds. Fix an admission of the first alone. Test the disputed trigger by membership of both kinds in the demand.
-/
namespace Talmud.TwoKindAdmission
open Catalog

def trigger (v : Person) (first second : Prop) :=
  v = «rabbi-shimon-b-lakish» ∧ first ∧ second

theorem diagnostic (a b : Prop) :
    (trigger «rabbi-shimon-b-lakish» a b ∧ ¬ trigger «rabbi-yochanan-b-napacha» a b) ↔
      a ∧ b := by
  simp [trigger, «rabbi-shimon-b-lakish», «rabbi-yochanan-b-napacha»]

def oaths (v : Person) (claims : Nat) :=
  if v = «rav» ∧ 0 < claims then 1 else claims

theorem grouping (n m : Nat) :
    oaths «rav» (n+m) < oaths «rav» n + oaths «rav» m ↔ 0 < n ∧ 0 < m := by
  simp [oaths]
  split <;> split <;> split <;> omega

end Talmud.TwoKindAdmission
