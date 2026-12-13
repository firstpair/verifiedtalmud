import VerifiedTalmud.Catalog

namespace Talmud.OtherAttendants
open Catalog
set_option autoImplicit false

/-! Intermediate answers in a dialectic. No cumulative final
ruling is inferred from the changing scope of the proposals. -/
inductive Argument where | faces | human | upper | celestial
def voice : Argument → Option Person
  | .human => some «rav-yehuda-b-rav-yehoshua»
  | .upper => some «abaye»
  | _ => none

def ground (a : Argument) (four human upper celestial : Prop) :=
  match a with
  | .faces => four
  | .human => human
  | .upper => upper
  | .celestial => celestial

theorem single_face (a : Argument) :
    ground a False True False False ↔
    voice a = some «rav-yehuda-b-rav-yehoshua» := by
  cases a <;> simp [ground,voice] <;> decide

theorem limit (a : Argument) :
    (∀ f h u c, ground a f h u c → u) ↔ voice a = some «abaye» := by
  cases a
  · exact iff_of_false (fun k => k True False False False trivial) (by decide)
  · exact iff_of_false (fun k => k False True False False trivial) (by decide)
  · exact iff_of_true (fun _ _ _ _ h => h) rfl
  · exact iff_of_false (fun k => k False False False True trivial) (by decide)

/-- A prohibition on worship need not preclude making. -/
def upperOnly (upper barred : Prop) := barred → upper
def worshipBar (celestial worshipped : Prop) := celestial → ¬worshipped

theorem distinct_acts (u c : Prop) :
    (∃ barred worshipped : Prop, upperOnly u barred ∧ worshipBar c worshipped ∧ ¬barred) := by
  exact ⟨False,False,fun h => False.elim h,fun _ => id,id⟩

/-- Here "barred" in upperOnly means making is prohibited.
The second baraita asserts this for celestial figures. -/
theorem contradiction (u c : Prop) :
    (∃ bar : Prop, upperOnly u bar ∧ (c → bar)) ↔ (c → u) := by
  constructor
  · rintro ⟨_,a,b⟩ h
    exact a (b h)
  · exact fun h => ⟨c,h,id⟩



end Talmud.OtherAttendants
