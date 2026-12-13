import VerifiedTalmud.Catalog
/-! Tamid 30b:3–4. SOURCE: Ezekiel is cited for the closure
of the southern wicket. MODEL: two possible entry points and ordered
event times. Order alone does not identify the point of entry. -/
namespace Talmud.NorthernWicket
open Catalog

inductive Side | north | south deriving DecidableEq

def entry (prophet : Person) (side : Side) := prophet=«ezekiel» ∧ side ≠ .south

def course (prophet : Person) (side : Side) (w c h g : Nat) :=
  entry prophet side ∧ w<c ∧ c<h ∧ h<g

theorem route (side : Side) (a b : Nat) :
    (∃ c h, course «ezekiel» side a c h b) ↔ side=.north ∧ a+3≤b := by
  constructor
  · rintro ⟨c,h,H⟩
    cases side <;> simp [course,entry] at * <;> omega
  · rintro ⟨rfl,H⟩
    exact ⟨a+1,a+2,by simp [course,entry]; omega⟩

theorem shortest (s : Side) (a c h : Nat) :
    course «ezekiel» s a c h (a+3) ↔ s=.north ∧ c=a+1 ∧ h=a+2 := by
  cases s <;> simp [course,entry] <;> omega

theorem orderAlone (a b : Nat) (h : a+3≤b) :
    ∃ c t, a<c ∧ c<t ∧ t<b ∧ ¬ course «ezekiel» .south a c t b := by
  exact ⟨a+1,a+2,by simp [course,entry]; omega⟩

theorem slack (a b : Nat) :
    (∃ c d h, c≠d ∧ course «ezekiel» .north a c h b ∧ course «ezekiel» .north a d h b) ↔ a+4≤b := by
  constructor
  · rintro ⟨c,d,h,ne,x,y⟩
    simp [course] at x y
    omega
  · intro H
    exact ⟨a+1,a+2,a+3,by simp [course,entry]; omega⟩

theorem shift (s : Side) (a c h g k : Nat) :
    course «ezekiel» s (a+k) (c+k) (h+k) (g+k) ↔ course «ezekiel» s a c h g := by
  simp [course]

end Talmud.NorthernWicket
