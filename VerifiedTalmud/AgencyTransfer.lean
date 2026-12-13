import VerifiedTalmud.Catalog

namespace Talmud.AgencyTransfer
open Catalog

/- SOURCE: Jerusalem Gittin 3:6:1–4. Both arguments in paragraph 4
appeal to the later agent's short declaration. Jeremiah also reports
that Abin bar Kahana retracted. Preserve the initial positions.
MODELING: A handoff and a later public statement are distinct events.
A count of outstanding parts represents completeness, not an account
of what the agency contains. All else needed for the appointment is
assumed. Extra speech is neither required nor forbidden in this model. -/

structure Handoff where
  parts : Nat
  passed : Nat
  feasible : passed ≤ parts
  declaresCourt : Prop
  repeatsWitness : Prop

def shortForm (h : Handoff) := h.declaresCourt ∧ ¬ h.repeatsWitness

def meets (p : Person) (h : Handoff) :=
  h.declaresCourt ∧ (p = «rebbi-abbin-b-cahana» ∨
    (p = «rabbi-yirmeyah» ∧ h.passed = h.parts))

theorem split (h : Handoff) :
    (meets «rebbi-abbin-b-cahana» h ∧ ¬ meets «rabbi-yirmeyah» h) ↔
      h.declaresCourt ∧ h.passed < h.parts := by
  have := h.feasible
  simp [meets, «rebbi-abbin-b-cahana», «rabbi-yirmeyah»]
  grind

theorem speechAlone (n : Nat) (hn : 0 < n) :
    ∃ a b : Handoff, a.parts = n ∧ b.parts = n ∧ shortForm a ∧ shortForm b ∧
      meets «rabbi-yirmeyah» a ∧ ¬ meets «rabbi-yirmeyah» b ∧
      meets «rebbi-abbin-b-cahana» b := by
  let a : Handoff := ⟨n,n,Nat.le_refl _,True,False⟩
  let b : Handoff := ⟨n,n-1,by omega,True,False⟩
  have k := (split b).mpr ⟨trivial,show n-1 < n by omega⟩
  exact ⟨a,b,rfl,rfl,⟨trivial,id⟩,⟨trivial,id⟩,⟨trivial,.inr ⟨rfl,rfl⟩⟩,k.2,k.1⟩

theorem bridge (possible : Handoff → Prop) :
    (∀ h, possible h → shortForm h →
      (meets «rebbi-abbin-b-cahana» h → meets «rabbi-yirmeyah» h)) ↔
    (∀ h, possible h → shortForm h → h.passed = h.parts) := by
  constructor
  · intro law h hp hs
    have no : ¬ (h.declaresCourt ∧ h.passed < h.parts) :=
      fun z => let k := (split h).mpr z; k.2 (law h hp hs k.1)
    have bound := h.feasible
    have := hs.1
    grind
  · exact fun law h hp hs _ => ⟨hs.1,.inr ⟨rfl,law h hp hs⟩⟩

def complete (h : Handoff) : Handoff :=
  { h with passed := h.parts, feasible := Nat.le_refl _ }

theorem handoffOnly (h : Handoff) :
    (shortForm (complete h) ↔ shortForm h) ∧
      (meets «rabbi-yirmeyah» (complete h) ↔ meets «rebbi-abbin-b-cahana» h) := by
  simp [shortForm,complete,meets]

theorem noSpeechDecoder (n : Nat) (positive : 0 < n) :
    ¬ ∃ decideFromWords : Prop → Prop → Prop,
      ∀ h : Handoff, h.parts = n →
        (decideFromWords h.declaresCourt h.repeatsWitness ↔ meets «rabbi-yirmeyah» h) := by
  obtain ⟨a,b,ha,hb,sa,sb,yes,no,_⟩ := speechAlone n positive
  rintro ⟨decoder,law⟩
  have words := (law a ha).mpr yes
  have same : a.declaresCourt = b.declaresCourt := propext (iff_of_true sa.1 sb.1)
  have omission : a.repeatsWitness = b.repeatsWitness := propext (iff_of_false sa.2 sb.2)
  rw [same,omission] at words
  exact no ((law b hb).mp words)

end Talmud.AgencyTransfer
