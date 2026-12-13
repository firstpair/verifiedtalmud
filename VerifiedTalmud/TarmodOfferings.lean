import VerifiedTalmud.Catalog
/-! Nazir 47a:1–4. SOURCE: Miriam of Tarmod had one application
of blood before impurity. Rav interprets Rabbi Eliezer's “all” as
offerings. MODEL: count outstanding offerings, not days. Counts beyond
one application are explanatory variations of the two accounting rules. -/
namespace Talmud.TarmodOfferings
open Catalog

def event (p : Person) (done total : Nat) :=
  p = «miriam-of-tarmod» ∧ done = 1 ∧ done < total

def due (p : Option Person) (done total : Nat) :=
  if p = some «rabbi-eliezer-b-hyrcanus» then total else total - done

def explains (via sage : Person) (prior length repeatDays repeatOfferings total : Nat) :=
  via = «rav» ∧ sage = «rabbi-eliezer-b-hyrcanus» ∧
  repeatDays = 7 ∧ repeatOfferings = due (some sage) prior total ∧ length > 7

theorem gap (n t : Nat) (h : event «miriam-of-tarmod» n t) :
    due (some «rabbi-eliezer-b-hyrcanus») n t = due none n t + 1 ∧ 0 < due none n t := by
  simp [event] at h; simp [due]; omega

theorem recovery (n t : Nat) (h : n ≤ t) :
    due (some «rabbi-eliezer-b-hyrcanus») n t - due none n t = n := by
  simp [due]; omega

theorem diagnose (n t : Nat) (h : n < t) :
    event «miriam-of-tarmod» n t ↔ due (some «rabbi-eliezer-b-hyrcanus») n t = due none n t + 1 := by
  simp [event,due]; omega

theorem separation (n t d : Nat) (h : event «miriam-of-tarmod» n t) (hd : d > 7) :
    explains «rav» «rabbi-eliezer-b-hyrcanus» n d 7 (due none n t + 1) t := by
  exact ⟨rfl,rfl,rfl,(gap n t h).1.symm,hd⟩

theorem scope (n t d a b : Nat) (h : explains «rav» «rabbi-eliezer-b-hyrcanus» n d a b t) :
    a < d ∧ b = t := by
  simp [explains,due] at h; omega

theorem unique (n t d a b : Nat) (h : event «miriam-of-tarmod» n t) (hd : d > 7) :
    explains «rav» «rabbi-eliezer-b-hyrcanus» n d a b t ↔ a = 7 ∧ b = due none n t + 1 := by
  rw [← (gap n t h).1]
  simp [explains,hd]

theorem recover_total (n t u s : Nat) (a : event «miriam-of-tarmod» n t) (b : event «miriam-of-tarmod» u s) :
    due none n t = due none u s ↔ t = s := by
  simp [event] at a b; simp [due]; omega

theorem overlap (n t : Nat) (h : n ≤ t) :
    due (some «rabbi-eliezer-b-hyrcanus») n t = due none n t ↔ n = 0 := by
  simp [due]; omega

end Talmud.TarmodOfferings
