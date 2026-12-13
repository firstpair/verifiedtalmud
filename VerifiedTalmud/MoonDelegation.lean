import VerifiedTalmud.Catalog

namespace Talmud.MoonDelegation
open Catalog

/- SOURCE: Jerusalem Rosh Hashanah 1:5:1–4. Eligibility to travel
on Sabbath, Akiva's reported treatment of witnesses and the baker's
objection to an inferred sanction are separate questions.
MODELING: Hold other conditions fixed. Use the reported number as
an unknown integer greater than forty. A cutoff model is hypothetical.
The identity of the head of Gader is deliberately not resolved. -/

def ordinary (temple keyMonth : Prop) := temple ∨ keyMonth

def limited (p : Person) (temple keyMonth clear : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ ordinary temple keyMonth ∧ ¬ clear

theorem soleDispute (t m c : Prop) :
    (¬ (ordinary t m ↔ limited «rabbi-yose-b-chalafta» t m c)) ↔
      (t ∨ m) ∧ c := by
  unfold limited ordinary
  grind

theorem templeChange (m c : Prop) :
    (limited «rabbi-yose-b-chalafta» True m c ∧
      ¬ limited «rabbi-yose-b-chalafta» False m c) ↔ ¬ m ∧ ¬ c := by
  unfold limited ordinary
  grind

def narrative (actor : Person) (n : Nat) (delay : Nat → Prop) :=
  actor = Person.akiva ∧ 40 < n ∧ delay n ∧ ¬ delay 1

theorem fits (n k : Nat) :
    narrative Person.akiva n (fun count => k ≤ count) ↔
      40 < n ∧ 2 ≤ k ∧ k ≤ n := by
  simp only [narrative,eq_self,true_and]
  omega

theorem intermediateOpen (n i : Nat) (many : 40 < n) (middle : 1 < i ∧ i < n) :
    ∃ a b : Nat, narrative Person.akiva n (fun count => a ≤ count) ∧
      narrative Person.akiva n (fun count => b ≤ count) ∧ a ≤ i ∧ ¬ b ≤ i := by
  exact ⟨2,n,(fits n 2).mpr (by omega),(fits n n).mpr (by omega),by omega,by omega⟩

theorem noNumberBlindRule (n : Nat) (delay : Nat → Prop) (h : narrative Person.akiva n delay) :
    ¬ ∃ constant : Prop, ∀ i, 1 ≤ i → (delay i ↔ constant) := by
  rintro ⟨v,k⟩
  obtain ⟨_,hn,yes,no⟩ := h
  exact no ((k 1 (by decide)).mpr ((k n (by omega)).mp yes))

structure Response where
  ban : Prop
  removal : Prop

def correction (witness subject sender : Person) (r : Response) :=
  witness = «rebbi-jehudah-the-baker» ∧ subject = Person.akiva ∧ sender = «rabban-gamliel» ∧
  ¬ r.ban ∧ r.removal

theorem differentMeasures (r : Response)
    (h : correction «rebbi-jehudah-the-baker» Person.akiva «rabban-gamliel» r) :
    ¬ (r.removal → r.ban) := by
  exact fun k => h.2.2.2.1 (k h.2.2.2.2)

theorem requiredAndActual (r : Response) (required : Prop)
    (h : correction «rebbi-jehudah-the-baker» Person.akiva «rabban-gamliel» r) :
    (required → r.ban) ↔ ¬ required := by
  simp [h.2.2.2.1]

end Talmud.MoonDelegation
