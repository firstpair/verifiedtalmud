import VerifiedTalmud.Catalog

namespace Talmud.LatePresence
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 2:3:1–2.
MODELING: Compare the two possible reference times for presence in the accidental case. Yose son of Abun supplies a particular context for the question of authorization. Treat that context only as a hypothesis, not a general permission. Do not resolve which Eliezer ben Jacob is meant. -/

def setting (p : Person) (leaning : Prop) :=
  p = «rebbi-yose-b-rebbu-abun» ∧ leaning

def present (arrival instant : Nat) := arrival ≤ instant

theorem exception (a start finish : Nat) (w : Prop) (h : setting «rebbi-yose-b-rebbu-abun» w) :
    (w ∧ present a finish ∧ ¬ present a start) ↔ start < a ∧ a ≤ finish := by
  simp [present,h.2]
  <;> omega

theorem distinguish (start finish : Nat) (w : Prop)
    (h : setting «rebbi-yose-b-rebbu-abun» w) :
    (∃ a, w ∧ present a finish ∧ ¬ present a start) ↔ start < finish := by
  simp only [exception _ _ _ _ h]
  constructor
  · rintro ⟨a,_,_⟩
    omega
  · exact fun k => ⟨finish,k,Nat.le_refl _⟩

theorem noConverse (s f : Nat) (h : s < f) :
    ∃ a b, present a f ∧ present b f ∧ present a s ∧ ¬ present b s := by
  exact ⟨s,f,Nat.le_of_lt h,Nat.le_refl _,Nat.le_refl _,Nat.not_le_of_gt h⟩

end Talmud.LatePresence
