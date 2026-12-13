import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah  1:5:1–2. Halaphta's egg parallel challenges flight as an explanation
of permission when three were designated and two found.
MODEL: same site and kind. Test an attempted alternative explanation shared
by both cases, without assigning the anonymous Sages to a final ruling.
-/
namespace Talmud.NestIdentity
open Catalog

def parallelCase (speaker : Person) (allow : Prop → Prop) :=
  speaker = «rebbi-halaphta-b-shal» ∧ (allow True ↔ allow False)

theorem uniform (p : Prop → Prop) (h : parallelCase «rebbi-halaphta-b-shal» p)
    (chicks : p True) : ∀ mobile, p mobile := by
  intro mobile
  by_cases m : mobile
  · rwa [eq_true m]
  · rw [eq_false m]
    exact h.2.mp chicks

theorem explanation (alternative : Prop) :
    parallelCase «rebbi-halaphta-b-shal» (fun mobile => mobile ∨ alternative) ↔
      alternative := by
  simp [parallelCase]

def remainder (authority : Person) (initial left taken added : Nat) :=
  authority = «rabi» ∧ taken ≤ initial ∧ added = 0 ∧ initial + added = left + taken

theorem uniqueLoss (n k : Nat) :
    (∃ removed, remainder «rabi» n k removed 0) ↔ k ≤ n := by
  simp [remainder]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨n-k, by omega, by omega⟩

theorem replacement (n k : Nat) (positive : 0 < k) :
    ∃ removed added, removed ≤ n ∧ n + added = k + removed ∧
      ¬remainder «rabi» n k removed added := by
  exact ⟨n,k,Nat.le_refl _,Nat.add_comm _ _,fun t => (Nat.ne_of_gt positive) t.2.2.1⟩

end Talmud.NestIdentity
