import VerifiedTalmud.Catalog

namespace Talmud.CarrySilence
open Catalog
set_option autoImplicit false

/- Keep the attribution to bare Rafram unresolved. The first datum is
   Rabbi Meir's additional Sabbath count. The other is the prescribed act. -/
def additional (p : Person) (before after : Nat) :=
  p = «rabbi-meir» ∧ after = before + 1

def fits (general exception : Prop) := general → exception

theorem ordinary_day_open (base : Nat) :
    ∃ noCarry withCarry, additional «rabbi-meir» base noCarry ∧
      additional «rabbi-meir» (base+1) withCarry ∧ withCarry > noCarry :=
  ⟨base+1,base+2,⟨rfl,rfl⟩,⟨rfl,rfl⟩,by omega⟩

theorem missing_condition (e : Prop) :
    (∀ g : Prop, fits g e → ¬g) ↔ ¬e := by
  constructor
  · exact fun h he => h True (fun _ => he) trivial
  · exact fun h g a hg => h (a hg)

theorem simultaneous (base : Nat) (exception : Prop) :
    (∃ daily total : Nat, 0 < daily ∧
       additional «rabbi-meir» (base+daily) total ∧ fits (daily > 0) exception)
      ↔ exception := by
  constructor
  · rintro ⟨_,_,hd,_,he⟩
    exact he hd
  · exact fun e => ⟨1,base+2,by decide,⟨rfl,rfl⟩,fun _ => e⟩

end Talmud.CarrySilence
