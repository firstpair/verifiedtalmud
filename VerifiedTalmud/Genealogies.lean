import VerifiedTalmud.Catalog

/-! Pesachim 62b:8–9. The Book of Genealogies.
SOURCE: two independent grounds for reluctance, eventual assent and
objection to a three-month timetable. MODELING: a hypothetical
comparison of required time, not an assumption of a universal study rate.
Use 12 months as a lower bound per calendar year, allowing extra months. -/
namespace Talmud.Genealogies
open Catalog

def origins (p : Person) (lod nehardea : Prop) :=
  p = «rabbi-simlai» ∧ lod ∧ nehardea

def outside (teacher : Person) (lod nehardea : Prop) :=
  teacher = «rabbi-yochanan-b-napacha» ∧ (lod ∨ nehardea)

theorem double_ground (l n : Prop) (s : origins «rabbi-simlai» l n) :
    outside «rabbi-yochanan-b-napacha» l False ∧
    outside «rabbi-yochanan-b-napacha» False n :=
  ⟨⟨rfl,.inl s.2.1⟩,⟨rfl,.inr s.2.2⟩⟩

theorem converse_fails :
    ¬ ∀ l n, outside «rabbi-yochanan-b-napacha» l n → origins «rabbi-simlai» l n := by
  intro h
  exact (h True False ⟨rfl,.inl trivial⟩).2.2

def precedent (student : Person) (elapsed required : Nat) :=
  student = «beruriah» ∧ 3*12 ≤ elapsed ∧ elapsed < required

def request (student : Person) (months : Nat) :=
  student = «rabbi-simlai» ∧ months = 3

theorem gap (elapsed required months : Nat)
    (p : precedent «beruriah» elapsed required) (r : request «rabbi-simlai» months) :
    12 * months ≤ elapsed ∧ 12 * months < required := by
  obtain ⟨_,e,h⟩ := p
  rw [r.2]
  omega

theorem comparison (elapsed b s months : Nat)
    (p : precedent «beruriah» elapsed b) (r : request «rabbi-simlai» months)
    (noFaster : b ≤ s) : months < s := by
  have := (gap _ _ _ p r).2
  omega

theorem speed_required (elapsed b s months : Nat)
    (p : precedent «beruriah» elapsed b) (r : request «rabbi-simlai» months)
    (success : s ≤ months) : 12 * s < b := by
  have := (gap _ _ _ p r).2
  omega

theorem exact_lower_bound (b : Nat) :
    (∃ e, precedent «beruriah» e b) ↔ 37 ≤ b := by
  constructor
  · rintro ⟨e,_,a,c⟩
    omega
  · intro h
    exact ⟨36,rfl,by decide,by omega⟩

theorem no_inference (e b : Nat) (p : precedent «beruriah» e b) :
    ∃ m, request «rabbi-simlai» m ∧
      (∃ s, 0 < s ∧ s ≤ m ∧ s < b) ∧ (∃ s, m < s ∧ s < b) := by
  have a := p.2
  exact ⟨3,⟨rfl,rfl⟩,⟨3,by decide,by decide,by omega⟩,4,by decide,by omega⟩

-- An extrapolation from the exceptional day is a separate assumption.
def exceptional (p : Person) (teachings teachers : Nat) :=
  p = «beruriah» ∧ teachings = 300 ∧ teachers = 300

theorem no_daily_rate (total : Nat) :
    (∃ count : Nat → Nat, exceptional «beruriah» (count 0) 300 ∧
       count 0 + count 1 = total) ↔ 300 ≤ total := by
  constructor
  · rintro ⟨f,⟨_,e,_⟩,h⟩
    omega
  · intro h
    refine ⟨fun d => if d = 0 then 300 else total - 300,⟨rfl,rfl,rfl⟩,?_⟩
    simp
    omega

end Talmud.Genealogies
