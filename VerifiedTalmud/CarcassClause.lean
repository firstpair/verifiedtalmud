import VerifiedTalmud.Catalog
/-! 70b:3. DISPUTE Jacob bar Abba tests the mammal reading. Rava reads the negative clause as concerning a bird. Restrict to the nonkosher examples. -/
namespace Talmud.CarcassClause
open Catalog

inductive Kind where
  | mammal
  | bird
  deriving DecidableEq

def interpretation (speaker : Person) (last : Kind) :=
  (speaker = «rebbi-jacob-b-rebbi-abun» ∧ last = .mammal) ∨ (speaker = «rava» ∧ last = .bird)

def consistent (k : Kind) (impure : Kind → Prop) := impure .mammal ∧ ¬ impure k

theorem possible (s : Person) (k : Kind) (h : interpretation s k) :
    (∃ f, consistent k f) ↔ s = «rava» := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have ne : «rebbi-jacob-b-rebbi-abun» ≠ «rava» := by decide
    simp [consistent,ne]
  · exact ⟨fun _ => rfl, fun _ => ⟨fun j => j = .mammal,rfl,by decide⟩⟩

theorem unique (k : Kind) (h : interpretation «rava» k) (f g : Kind → Prop)
    (hf : consistent k f) (hg : consistent k g) : ∀ i, f i ↔ g i := by
  have ne : «rava» ≠ «rebbi-jacob-b-rebbi-abun» := by decide
  simp [interpretation,ne] at h
  subst k
  cases hf
  cases hg
  intro i
  cases i <;> grind

/-- Test the proposed negative clause against an arbitrary mammal rule.
Jacob's objection arises precisely when this negative clause would deny
impurity to a mammal already included by that rule. -/
theorem objection (s : Person) (k : Kind) (h : interpretation s k) :
    (∀ f : Kind → Prop, f .mammal → f k) ↔ s = «rebbi-jacob-b-rebbi-abun» := by
  constructor
  · intro forces
    rcases h with ⟨e,_⟩ | ⟨e,rfl⟩
    · exact e
    · have bad := forces (fun i => i = .mammal) rfl
      cases bad
  · intro hs
    have ne : «rebbi-jacob-b-rebbi-abun» ≠ «rava» := by decide
    have hk : k = .mammal := by unfold interpretation at h; grind
    subst k
    exact fun _ hf => hf

end Talmud.CarcassClause
