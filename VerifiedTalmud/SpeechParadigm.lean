import VerifiedTalmud.Catalog

namespace Talmud.SpeechParadigm
open Catalog
set_option autoImplicit false

/-! Test the proposed inference from verbal forms, not the
historic language of a conversation. -/
inductive Episode where | family | tithes
def named (e : Episode) (p : Person) :=
  e = .family ∧ (p = «laban» ∨ p = «betuel»)

def survives (afterOnly : Prop) (e : Episode) :=
  afterOnly → e = .tithes

theorem filter_family (afterOnly : Prop) (e : Episode)
    (h : named e «laban» ∨ named e «betuel») :
    survives afterOnly e ↔ ¬afterOnly := by
  have k : e = .family := h.elim And.left And.left
  simp [survives,k]

/-- Both cases are raised as objections. The force of the earlier
one is left conditional on accepting the linguistic inference. -/
def challenge (restricted familyEvidence : Prop) :=
  ∃ e, survives restricted e ∧ (e = .family → familyEvidence)

theorem still_open (r f : Prop) : challenge r f := by
  exact ⟨.tithes,fun _ => rfl,by simp⟩

inductive Use where | song | latinUse | lament | speech | writing
inductive ListVersion where | reported | extended
def attributed : ListVersion → Option Person
  | .reported => some «rebbi-jonathan-from-bet-gubrin»
  | .extended => none
def includes (v : ListVersion) (u : Use) :=
  u ≠ .writing ∨ v = .extended

theorem difference (u : Use) :
    includes .extended u ∧ ¬includes .reported u ↔ u = .writing := by
  simp [includes]

theorem attribution (v : ListVersion) :
    (∀ u, includes v u) ↔ attributed v ≠ some «rebbi-jonathan-from-bet-gubrin» := by
  cases v
  · simp [includes,attributed]
  · simp [includes,attributed]

theorem speech_alone :
    ¬ ∃ f : Prop → Option Person, ∀ v, f (includes v .speech) = attributed v := by
  rintro ⟨f,h⟩
  have a := h .reported
  have b := h .extended
  simp [includes,attributed] at a b
  exact (by decide : some «rebbi-jonathan-from-bet-gubrin» ≠ none) (a.symm.trans b)

end Talmud.SpeechParadigm
