import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 5:1:3,5–6.
MODEL: Compare what each version expressly excludes, without deciding
whether the two conditions are cumulative. Keep the compensation question
open and distinguish choice of path from permission.
-/

namespace Talmud.FieldAccess
open Catalog

abbrev passes (reporter source : Person) (fenugreek uproot : Bool) : Prop :=
  (reporter = «rebbi-levi-b-birai» ∧ source = «rabbi-yehoshua-b-levi» ∧ fenugreek = false) ∨
  (reporter = «rabbi-tanchum-b-chiya» ∧ source = «rabbi-elazar-b-yose» ∧ uproot = false)

theorem sameOutcome (f u : Bool) :
    (passes «rebbi-levi-b-birai» «rabbi-yehoshua-b-levi» f u ↔
     passes «rabbi-tanchum-b-chiya» «rabbi-elazar-b-yose» f u) ↔ f = u := by
  cases f <;> cases u <;> decide

theorem noImplication :
    (∃ f u, passes «rebbi-levi-b-birai» «rabbi-yehoshua-b-levi» f u ∧
      ¬ passes «rabbi-tanchum-b-chiya» «rabbi-elazar-b-yose» f u) ∧
    (∃ f u, passes «rabbi-tanchum-b-chiya» «rabbi-elazar-b-yose» f u ∧
      ¬ passes «rebbi-levi-b-birai» «rabbi-yehoshua-b-levi» f u) := by
  exact ⟨⟨false,true,by decide⟩,⟨true,false,by decide⟩⟩

theorem jointRestriction (f u : Bool) :
    (passes «rebbi-levi-b-birai» «rabbi-yehoshua-b-levi» f u ∧
     passes «rabbi-tanchum-b-chiya» «rabbi-elazar-b-yose» f u) ↔
    f = false ∧ u = false := by
  cases f <;> cases u <;> decide

def path (authority : Person) (cleared rain now : Nat) : Prop :=
  authority = «joshua» ∧ cleared ≤ now ∧ now < rain

theorem twoFields (a b c d : Nat) :
    (∃ t, path «joshua» a b t ∧ path «joshua» c d t) ↔ max a c < min b d := by
  constructor
  · rintro ⟨_,⟨_,_,_⟩,⟨_,_,_⟩⟩
    omega
  · intro e
    exact ⟨max a c,⟨rfl,by omega,by omega⟩,⟨rfl,by omega,by omega⟩⟩

/-- In the saffron example compare a detour just sufficient to bypass
    the obstruction with the choice to remain on the road. -/
def detour (reporter authority : Person) (needed actual : Nat) : Prop :=
  reporter = «rav-yehudah-b-yechezkel» ∧ authority = «rav» ∧
  needed ≤ actual ∧ actual ≤ needed

def observed (traveler : Person) (offRoad : Bool) : Prop :=
  (traveler = «jehudah-b-pappos» ∧ offRoad = false) ∨
  ((traveler = «rabban-gamliel» ∨ traveler = «rabbi-yehoshua-b-hananyah») ∧ offRoad = true)

theorem permissionNotCompulsion (need : Nat) :
    detour «rav-yehudah-b-yechezkel» «rav» need need ∧
    observed «jehudah-b-pappos» false ∧ observed «rabban-gamliel» true ∧
    ¬ ∃ b, observed «rabbi-yehoshua-b-hananyah» b ∧ observed «jehudah-b-pappos» b := by
  refine ⟨⟨rfl,rfl,by omega,by omega⟩,?_,?_,?_⟩
  · unfold observed; decide
  · unfold observed; decide
  · simp [observed,«rabbi-yehoshua-b-hananyah»,«jehudah-b-pappos»,«rabban-gamliel»]

def charge (reader : Person) (loss : Nat) := if reader = «rabbi-ila-jerusalem» then 0 else loss

theorem distinctInferences (loss : Nat) :
    charge «rabbi-ila-jerusalem» loss ≠ loss ↔ loss > 0 := by
  simp [charge]
  omega

end Talmud.FieldAccess
