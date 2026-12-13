import VerifiedTalmud.Catalog
/-! Kiddushin 29b:11,14–15. Model the sharpness of the son's studies on
return, leaving diligence and retention open. The later geographic
reconciliation is kept separate from the earlier personal exception. -/
namespace Talmud.StudyPriority
open Catalog
structure Report where
  diligent : Bool
  sharp : Bool
  retains : Bool

def sonFirst (speaker : Option Person) (r : Report) :=
  speaker = some «rabbi-yehudah-b-ilai» ∧ r.diligent ∧ r.sharp ∧ r.retains

def returned (father son teacher : Person) (r : Report) :=
  father = «rav-aha-b-yaakov» ∧ son = «rav-yaakov-son-of-rav-aha-bar-yaakov» ∧
  teacher = «abaye» ∧ r.sharp = false

theorem disagreement (r : Report) :
    (sonFirst (some «rabbi-yehudah-b-ilai») r ∧ ¬ sonFirst none r) ↔
    r.diligent ∧ r.sharp ∧ r.retains := by simp [sonFirst]

theorem agreement (r : Report)
    (h : returned «rav-aha-b-yaakov» «rav-yaakov-son-of-rav-aha-bar-yaakov» «abaye» r) :
    ∀ p, ¬ sonFirst p r := by simp [sonFirst,h.2.2.2]

theorem still_open (d k : Bool) :
    ∃ r, returned «rav-aha-b-yaakov» «rav-yaakov-son-of-rav-aha-bar-yaakov» «abaye» r ∧
      r.diligent = d ∧ r.retains = k :=
  ⟨⟨d,false,k⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem changed_evidence (r : Report)
    (h : returned «rav-aha-b-yaakov» «rav-yaakov-son-of-rav-aha-bar-yaakov» «abaye» r) :
    (¬ sonFirst (some «rabbi-yehudah-b-ilai») r ∧
      sonFirst (some «rabbi-yehudah-b-ilai») {r with sharp := true}) ↔
    r.diligent ∧ r.retains := by simp [sonFirst,h.2.2.2]

def marryFirst (reporter speaker : Person) (choice : Bool) :=
  (reporter = «rav-yehudah-b-yechezkel» ∧ speaker = «shmuel-(amora)» ∧ choice) ∨
  (reporter = «rabbi-yochanan-b-napacha» ∧ speaker = reporter ∧ choice = false)

def accounts (f : Bool → Bool) (a b : Bool) :=
  marryFirst «rav-yehudah-b-yechezkel» «shmuel-(amora)» (f a) ∧
  marryFirst «rabbi-yochanan-b-napacha» «rabbi-yochanan-b-napacha» (f b)

theorem orders (x y : Bool) :
    (marryFirst «rav-yehudah-b-yechezkel» «shmuel-(amora)» x ∧
    marryFirst «rabbi-yochanan-b-napacha» «rabbi-yochanan-b-napacha» y) ↔
    x = true ∧ y = false := by
  simp [marryFirst,show «rav-yehudah-b-yechezkel» ≠ «rabbi-yochanan-b-napacha» by decide,
    show «rabbi-yochanan-b-napacha» ≠ «rav-yehudah-b-yechezkel» by decide]

theorem contextual (a b : Bool) :
    (∃ f, accounts f a b) ↔ a ≠ b := by
  simp only [accounts,orders]
  constructor
  · rintro ⟨f,x,y⟩ rfl
    simp [x] at y
  · intro h
    exact ⟨fun x => decide (x = a), by simp, by simp [Ne.symm h]⟩

theorem determined (f : Bool → Bool) (a b : Bool) (h : accounts f a b) :
    ∀ x, f x = true ↔ x = a := by
  have e := (contextual a b).mp ⟨f,h⟩
  rw [accounts,orders] at h
  intro x
  cases a <;> cases b <;> cases x <;> simp_all

theorem exception_fit (cannotDelay : Bool) :
    marryFirst «rav-yehudah-b-yechezkel» «shmuel-(amora)» cannotDelay ↔
    ¬ marryFirst «rabbi-yochanan-b-napacha» «rabbi-yochanan-b-napacha» cannotDelay := by
  cases cannotDelay <;> unfold marryFirst <;> decide
end Talmud.StudyPriority
