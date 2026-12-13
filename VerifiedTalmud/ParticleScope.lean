import VerifiedTalmud.Catalog

namespace Talmud.ParticleScope
open Catalog

/- SOURCE: Bekhorot 6b:3–5.
MODELING: Distinguish a local interpretation of one et from a program requiring an interpretation at every occurrence. Stopping records absence of an interpretation for that reader, not a proof of impossibility. -/

def stop (reader : Person) (atVerse : Nat) (solved : Nat → Prop) :=
  reader = «shimon-haamasoni» ∧ (∀ i, i < atVerse → solved i) ∧ ¬ solved atVerse
def addition (reader : Person) (atVerse : Nat) (before after : Nat → Prop) :=
  reader = Person.akiva ∧ ∀ i, after i ↔ before i ∨ i = atVerse

theorem repaired {k s t} (h : stop «shimon-haamasoni» k s) (a : addition Person.akiva k s t) :
    ∀ i, i ≤ k → t i := by
  intro i le
  apply (a.2 i).mpr
  by_cases eq : i = k
  · exact Or.inr eq
  · exact Or.inl (h.2.1 i (by omega))

theorem remainder {k s t} (h : stop «shimon-haamasoni» k s) (a : addition Person.akiva k s t) :
    (∀ i, t i) ↔ ∀ i, k < i → s i := by
  constructor
  · intro all i lt
    exact ((a.2 i).mp (all i)).resolve_right (by omega)
  · intro later i
    by_cases e : i ≤ k
    · exact repaired h a i e
    · exact (a.2 i).mpr (Or.inl (later i (by omega)))

theorem localOnly (k : Nat) :
    ∃ s t, stop «shimon-haamasoni» k s ∧ addition Person.akiva k s t ∧ ¬ t (k+1) := by
  refine ⟨fun i => i < k,fun i => i ≤ k,⟨rfl,fun _ h => h,by omega⟩,⟨rfl,?_⟩,by omega⟩
  intro i
  omega

end Talmud.ParticleScope
