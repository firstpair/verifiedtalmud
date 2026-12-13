import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 7:1:3. The hiring site supplies the custom. The court's default
is for an ordinary day where no custom exists. Keep the Friday variant
and its separate allowance out of the ordinary-day equations.
MODELING: fixed daylight length and two nonnegative extension periods.
-/

namespace Talmud.HiringCustom
open Catalog

inductive Place where | tiberias | maon
open Place

def localHours (place : Place) (day dawn dusk : Nat) :=
  match place with
  | tiberias => day
  | maon => dawn + day + dusk

def defaultHours (reporter : Person) (day dusk hours : Nat) :=
  (reporter = «jehudah-b-buni» ∨ reporter = «rabbi-ammi» ∨
    reporter = «rav-yehudah-b-yechezkel») ∧ hours = day + dusk

theorem betweenCustoms (d a b n : Nat)
    (h : defaultHours «jehudah-b-buni» d b n) :
    (localHours tiberias d a b < n ∧ n < localHours maon d a b) ↔
      0 < a ∧ 0 < b := by
  unfold defaultHours at h
  simp only [localHours]
  omega

theorem recoverExtensions (d a b n : Nat)
    (h : defaultHours «rabbi-ammi» d b n) :
    localHours maon d a b - n = a ∧ n - localHours tiberias d a b = b := by
  unfold defaultHours at h
  simp only [localHours]
  omega

theorem localTotalsInsufficient (d extra : Nat) (pos : 0 < extra) :
    ∃ x y, defaultHours «rav-yehudah-b-yechezkel» d 0 x ∧
      defaultHours «rav-yehudah-b-yechezkel» d extra y ∧ x < y ∧
      localHours maon d extra 0 = localHours maon d 0 extra := by
  refine ⟨d,d+extra,?_,?_,by omega,?_⟩ <;> simp [localHours,defaultHours,Nat.add_comm]

theorem residenceCannotDecide (d a b : Nat) (p : 0 < a+b) :
    ¬∃ f : Place → Nat, ∀ home hired, f home = localHours hired d a b := by
  rintro ⟨f,h⟩
  have e := (h tiberias tiberias).symm.trans (h tiberias maon)
  simp only [localHours] at e
  omega

end Talmud.HiringCustom
