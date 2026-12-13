import VerifiedTalmud.Catalog

namespace Talmud.ContainerMarks
open Catalog

/- SOURCE: Jerusalem Maaser Sheni 4:6:1,4–5. Compare the vessel
marked "offering", the stale heave label, and two accounts of a sum.
MODELING: Boolean findings stand for the cited cases only. An unchanged
label is a possible observation in both histories. Account for the
200-to-100 shortfall by removal alone or by a complete replacement. -/

def designation (p : Person) (metal vessel contents : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ (vessel ↔ metal) ∧ (contents ↔ ¬ metal)

theorem objection (m v c : Prop) (h : designation «rabbi-yehudah-b-ilai» m v c) :
    (v → c) ↔ ¬ m := by
  unfold designation at h
  grind

theorem recoverMaterial (m n v c : Prop)
    (h : designation «rabbi-yehudah-b-ilai» m v c)
    (k : designation «rabbi-yehudah-b-ilai» n v c) : m = n := by
  exact propext (h.2.1.symm.trans k.2.1)

def oldMark (p : Person) (old current reused : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ old ∧ (¬ reused → current)

theorem underdetermined :
    ¬ ∃ infer : Prop → Prop, ∀ old current reused,
      oldMark «rabbi-yose-b-chalafta» old current reused → (infer old ↔ current) := by
  rintro ⟨f,h⟩
  have yes := (h True True False ⟨rfl,trivial,fun _ => trivial⟩).mpr trivial
  exact (h True False True ⟨rfl,trivial,fun k => k trivial⟩).mp yes

theorem whenForced (reused : Prop) :
    (∀ c, oldMark «rabbi-yose-b-chalafta» True c reused → c) ↔ ¬ reused := by
  exact ⟨fun h r => h False ⟨rfl,trivial,fun k => k r⟩, fun n _ h => h.2.2 n⟩

def removal (p : Person) (original missing found : Nat) :=
  p = rabi ∧ original = missing + found

theorem remainder (x missing : Nat) :
    removal rabi (2*x) missing x ↔ missing = x := by
  simp only [removal,eq_self,true_and]
  omega

theorem competingHistories (x : Nat) (pos : 0 < x) :
    ∃ removed replacement, removed ≠ x ∧
      removal rabi (2*x) x x ∧ removed = 2*x ∧ 2*x - removed + replacement = x := by
  refine ⟨2*x,x,?_⟩
  simp [remainder]
  omega

end Talmud.ContainerMarks
