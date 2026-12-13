import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin  6:8:8. First Sabbath emergency and two reports of Rav Judah.
MODEL: count Sabbaths starting at one. Test the scope of this specific
dispensation only. Read the Bar Delaiah example as a condition in the
narrower report. No pairing of the two earlier transmitters is assumed.
-/
namespace Talmud.CourtyardEmergency
open Catalog

def scope (source : Person) (week : Nat) (urgent : Prop) :=
  source = «rav-nahman-b-jehudah» ∧ week = 1 ∧ urgent

def allowance (reporter : Person) (week : Nat) (urgent generous : Prop) :=
  scope «rav-nahman-b-jehudah» week urgent ∧
  ((reporter = «rebbi-yose-b-rebbu-abun» ∧ generous) ∨ reporter = «rabbi-abba»)

theorem difference (w : Nat) (e g : Prop) :
    ¬(allowance «rebbi-yose-b-rebbu-abun» w e g ↔ allowance «rabbi-abba» w e g) ↔
      scope «rav-nahman-b-jehudah» w e ∧ ¬g := by
  simp [allowance,«rabbi-abba»,«rebbi-yose-b-rebbu-abun»]

theorem delay (w : Nat) (e g : Prop) (n : Nat)
    (a : allowance «rabbi-abba» w e g) :
    allowance «rebbi-yose-b-rebbu-abun» (w+n) e g ↔ n = 0 ∧ g := by
  simp [allowance,scope,«rabbi-abba»,«rebbi-yose-b-rebbu-abun»] at *
  grind

theorem ambiguousReading (w : Nat) (e coin bread : Prop) :
    ¬(allowance «rebbi-yose-b-rebbu-abun» w e coin ↔
      allowance «rebbi-yose-b-rebbu-abun» w e bread) ↔
      scope «rav-nahman-b-jehudah» w e ∧ ¬(coin ↔ bread) := by
  simp [allowance,«rabbi-abba»,«rebbi-yose-b-rebbu-abun»]

end Talmud.CourtyardEmergency
