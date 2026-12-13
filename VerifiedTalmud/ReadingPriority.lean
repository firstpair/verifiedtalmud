import VerifiedTalmud.Catalog

namespace Talmud.ReadingPriority
open Catalog

/- SOURCE: Jerusalem Megillah 3:5:1,3–4.
MODELING: Counts concern only the competing four-reader allocations. The scribe tests the explanation against seven readers. No seven-reader allocation is supplied. For the question put by Jeremiah the Scribe, only inclusion of a New Moon reading is tested, not exclusion of all other readings.
The catalog key for Eudaimon of Haifa represents אבדומא דחיפה as rendered here. This does not identify him historically with every similar spelling. -/

def schedule (newMoon hanukkah total : Nat) :=
  newMoon + hanukkah = total ∧ 0 < newMoon ∧ 0 < hanukkah

def rationale (authority : Person) (n h : Nat) :=
  authority = «rebbi-eudaimon-from-haifa» ∧ schedule n h 4 ∧ h = 3

def challenge (scribe : Person) (n h : Nat) :=
  scribe = «bar-shelemiah-the-scribe» ∧ schedule n h 7

theorem uniqueFourth (n h : Nat) :
    rationale «rebbi-eudaimon-from-haifa» n h ↔ n = 1 ∧ h = 3 := by
  simp [rationale, schedule]
  omega

theorem reversedShare (n h : Nat) (e : rationale «rebbi-eudaimon-from-haifa» n h) :
    schedule h n 4 ∧ ¬ rationale «rebbi-eudaimon-from-haifa» h n := by
  rw [uniqueFourth] at e ⊢
  unfold schedule
  omega

theorem question (n h : Nat) (s : challenge «bar-shelemiah-the-scribe» n h) :
    ¬ rationale «rebbi-eudaimon-from-haifa» n h ∧
    (n = 1 → h = 6) ∧ (h = 3 → n = 4) := by
  rw [uniqueFourth]
  unfold challenge schedule at s
  omega

theorem undecided : ∃ n h, challenge «bar-shelemiah-the-scribe» n h ∧
    challenge «bar-shelemiah-the-scribe» h n ∧ n ≠ h := by
  exact ⟨1,6,⟨rfl, by unfold schedule; omega⟩,⟨rfl, by unfold schedule; omega⟩, by decide⟩


def answer (asker : Person) (n : Nat) :=
  asker = «jeremiah-the-scribe» ∧ 0 < n

theorem tooWeak :
    ∃ n h, answer «jeremiah-the-scribe» n ∧ answer «jeremiah-the-scribe» h ∧
      challenge «bar-shelemiah-the-scribe» n h ∧
      challenge «bar-shelemiah-the-scribe» h n ∧ n ≠ h := by
  obtain ⟨n,h,a,b,ne⟩ := undecided
  exact ⟨n,h,⟨rfl,a.2.2.1⟩,⟨rfl,b.2.2.1⟩,a,b,ne⟩

end Talmud.ReadingPriority
