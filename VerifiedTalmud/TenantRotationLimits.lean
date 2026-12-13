import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 9:7:1–2 and 9:8:1–2.
MODEL: Record the printed crop and the alternative in Guggenheimer
note 64 independently. Test which choices are ruled out by a repetition
objection, without claiming that avoiding it suffices for permission.
-/

namespace Talmud.TenantRotationLimits
open Catalog

inductive Crop | barley | wheat | flax
  deriving DecidableEq

abbrev objection (speaker listener : Person) (alternate : Bool) (last next : Crop) : Prop :=
  speaker = «rebbi-menahem-the-brother-of-rebbi-gorion» ∧
  listener = «rabbi-ila-jerusalem» ∧ last = next ∧
  next = (if alternate then .wheat else .barley)

theorem unstable (a b : Crop) :
    (¬ (objection «rebbi-menahem-the-brother-of-rebbi-gorion» «rabbi-ila-jerusalem» false a b ↔
      objection «rebbi-menahem-the-brother-of-rebbi-gorion» «rabbi-ila-jerusalem» true a b)) ↔
    a = b ∧ a ≠ .flax := by
  cases a <;> cases b <;> decide

theorem robustChoice (a b : Crop) :
    (∀ v, ¬ objection «rebbi-menahem-the-brother-of-rebbi-gorion» «rabbi-ila-jerusalem» v a b) ↔
      a ≠ b ∨ b = .flax := by
  cases a <;> cases b <;> decide

theorem substitutions (last : Crop) :
    (∃ v, objection «rebbi-menahem-the-brother-of-rebbi-gorion» «rabbi-ila-jerusalem» v last .barley ∧
      ¬ objection «rebbi-menahem-the-brother-of-rebbi-gorion» «rabbi-ila-jerusalem» v last .wheat) ↔
      last = .barley := by
  cases last <;> decide

/-- Only within the alternative reading in which relative yield matters.
    Test the exact double named in the passage. -/
def exceptionCase (w b : Nat) : Prop :=
  b = 2*w

theorem combinedYield (w b x y : Nat)
    (h : exceptionCase w b) :
    exceptionCase (w+x) (b+y) ↔
    exceptionCase x y := by
  simp [exceptionCase] at h ⊢
  omega

theorem aggregateMisleads (n : Nat) (hn : 0 < n) :
    ∃ b y, exceptionCase (n+n) (b+y) ∧
    ¬ exceptionCase n b ∧
    ¬ exceptionCase n y := by
  refine ⟨2*n-1,2*n+1,?_⟩
  simp [exceptionCase]
  omega

def firstSeason (term year : Nat) := term ≥ 7 ∧ year = 1

theorem calendarSlack (n y : Nat) (h : firstSeason n y) :
    y + 3 ≤ n ∧ n - (y + 3) ≥ 3 := by
  unfold firstSeason at h
  omega

theorem insufficientRationale (n : Nat) :
    (1 + 3 ≤ n ∧ ¬ firstSeason n 1) ↔ 4 ≤ n ∧ n ≤ 6 := by
  simp [firstSeason]
  omega

end Talmud.TenantRotationLimits
