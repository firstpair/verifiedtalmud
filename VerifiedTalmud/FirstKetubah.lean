import VerifiedTalmud.Catalog
/-! 4:3:1. SOURCE the two betrothals and two completed marriages described in the Mishnah. MODELING compare the recipient for first versus second payment. -/
namespace Talmud.FirstKetubah
open Catalog

def father (v : Option Person) (married first : Prop) :=
  ¬ married ∨ (v = some «rabbi-yehudah-b-ilai» ∧ first)

theorem disputedCase (m a : Prop) : father (some «rabbi-yehudah-b-ilai») m a ∧ ¬ father none m a ↔ m ∧ a := by
  simp [father]
  grind

theorem second (m : Prop) : father (some «rabbi-yehudah-b-ilai») m False ↔ father none m False := by simp [father]

theorem fatherBoth (v : Option Person) (m : Prop) :
    father v m True ∧ father v m False ↔ ¬ m := by
  simp [father]
  grind

end Talmud.FirstKetubah
