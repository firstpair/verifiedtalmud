import VerifiedTalmud.Catalog

namespace Talmud.AdditionPromise
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 5:1:1,6.
MODELING: Only the difference in the stipulated addition. Use any fixed base amount and the stated two marriage stages. The conflicting reports in Yonatan’s name are alternatives. Yonatan records the name in this passage only. -/

def accepts (via judge : Person) (married : Prop) (base extra paid : Nat) :=
  via = «rebbi-alexis» ∧ judge = «rabbi-elazar-b-azaryah» ∧
  ((married ∧ paid = base+extra) ∨ (¬ married ∧ paid = base))

theorem commonPayment (m : Prop) (b e : Nat) :
    accepts «rebbi-alexis» «rabbi-elazar-b-azaryah» m b e (b+e) ↔ m ∨ e = 0 := by
  by_cases h : m <;> simp [accepts,h]

theorem infer {m : Prop} {b e p : Nat} (pos : 0 < e)
    (h : accepts «rebbi-alexis» «rabbi-elazar-b-azaryah» m b e p) :
    (p > b ↔ m) ∧ (p = b ↔ ¬ m) := by
  rcases h.2.2 with ⟨hm,k⟩ | ⟨hm,k⟩
  · simp [hm,k,pos,Nat.ne_of_gt pos]
  · simp [hm,k]

def alternatives (via source : Person) (endorse : Prop) (positive : Bool) :=
  via = «rav-zera» ∧ source = «rabbi-yonatan» ∧ (endorse ↔ positive = true)

theorem incompatible (e : Prop) :
    ¬ (alternatives «rav-zera» «rabbi-yonatan» e true ∧
       alternatives «rav-zera» «rabbi-yonatan» e false) := by
  rintro ⟨a,b⟩
  exact Bool.noConfusion (b.2.2.mp (a.2.2.mpr rfl))

end Talmud.AdditionPromise
